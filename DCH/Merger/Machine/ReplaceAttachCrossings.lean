module

public import DCH.Merger.Machine.ReplaceCrossPlan
public import DCH.Merger.Machine.LostEqualityRequests

/-! Connect the physical records produced by the interior scan to
the writer. The two retained ports and the ordered reply list suffice
to construct all four-word arguments. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open scoped Classical

variable {was : Storage} {t v : Mem} {I : Inputs} {d : Bool} {p : Point} {L : List Point} {root l r : ℕ}
  {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was t I d p L root l r A B es xs slots} {prior room : Point→Bool→ℕ}
local notation "J" => I.replace d p L

variable {s : Mem} {dir : ℕ} {addr : Tagged→ℕ} {old : Ray→Option RayRow}
  {lost born : List Row} {ent : BridgeEntry post prior v room} {atlas : Atlas I (fun g => SharedHandle.Creation.cells g A B)}
local notation "before_" => BridgeImage was I root l r A B es prior dir addr old atlas

local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)
variable {G : Finset Shortcut} {table : CandidateTable (I.side (!d)).toFinset} {a b c e : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset G}
  {whole : Sites table a b} {part : whole.Local c e} {first last : SiteEnd (I.side (!d)).toFinset ((I.replace d p L).side d).toFinset G}
  {after_ : Sites table first last} {n : ℕ} {patch : ArchivePatch part after_ n}


variable {x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch}
  {arr : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset G))} {phaseWork : ℕ}
  {P : Set ℕ} {pub : Point→EndRow} {oldRows : List SiteRow} {stop : Word}

variable {owners : Point→OwnerPair} {edges : Point→Proposal} {items : Point→Binding} {cost : ℕ} {u : Mem}
local notation "inner_" => interior patch.window.live
local notation "prev_" => patch.old.localPart.live
local notation "change_" => finiteTags (J) \ finiteTags I

local notation "cur_" => headTo stop oldRows
local notation "known_" => knownOwners I owners
local notation "batch_" => BatchResult d cur_ stop s inner_ edges known_ u items cost

local notation "ran_" => BatchResult d cur_ stop v inner_ edges known_ u items cost
local notation "result_" => crossReturn t u
local notation "updated_" => publishedPairs I owners items
local notation "pub_" => publicEvent updated_

variable {selected : Point→ℕ} {start : ℕ} {priorRows : List SiteRow} {faces : Point→EndRow}
  {D : Set Point} {loc inc : Point→ℕ}
local notation "prior_" => MarkedSites v.heap faces (publicEvent owners) (guardOf d selected owners) whole start priorRows P D loc inc d
local notation "guards_" => guardOf d selected updated_
local notation "active_" => first::after_.records
local notation "right_" => patch.window.live.rightCrossings
local notation "keys_" => patch.low::patch.window.live.records

local notation "index_" => GuardRegistry post v room dir addr start priorRows selected owners
local notation "orig_" => guardOf d selected owners
local notation "protected_" => ent.ProtectedEvents dir addr
local notation "freshIds_" => batchIds known_ items inner_
local notation "private_" => post.archivePrivate room dir addr pub_

local notation "lo_" => Prod.fst patch.old.low.point
local notation "hi_" => Prod.fst patch.old.high.point
local notation "live_" => patch.window.live
local notation "updates_" => updatedFaces lo_ hi_ faces (faceMap items)
local notation "hull_" => post.chain false++post.chain true

local notation "registry_" => FaceRegistry post v room dir addr faces G

local notation "reserved_" => IncidenceSpace post room P D loc inc
local notation "marks_" => Marks v.heap P (publicEvent owners) (patch.old.localPart.live.records.map ownerKey) oldRows
local notation "outputs_" => ent.Boundaries result_ dir addr pub_

local notation "a₀" => Prod.fst patch.low.point
local notation "a₁" => Prod.fst patch.high.point
local notation "oldPort" => endPort orig_ (publicEvent owners) faces
local notation "newPort" => endPort guards_ pub_ updates_
local notation "fetch_" => sourceRef orig_ (publicEvent owners) faces edges a₀ a₁
local notation "answers_" => requestAt a₀ a₁ (fun q => Binding.out (items q))
local notation "enq_" => List.map (fun q => Binding.out (items q)) inner_
local notation "jobs_" => List.map (Draft.args guards_ pub_) (drafts updates_ live_)
local notation "packets_" => List.map (packetBand fetch_) patch.window.live.bands

theorem WindowGeometry.reuse_port (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (ok : I.Legal) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (ex : exclusive I) (bracket : lo_<x.left.1 ∧ x.right.1<hi_)
    {z} (m : z∈keys_) (off : ¬(a₀<z.point.1 ∧ z.point.1<a₁)) :
    newPort z=oldPort z := by
  cases z with
  | selected => rfl
  | equality g =>
    rw [patch.lowColumn,patch.highColumn] at off
    have known := x.exterior_event ok legal gp ex bracket (window_key m) off
    have away : ¬(lo_<g.point.1 ∧ g.point.1<hi_) := off
    simp [endPort,ownerKey,guardOf,publishedPairs,publicEvent,crossingWord,crossingOf,known,
      updatedFaces,away]

theorem WindowGeometry.supplied (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (ok : I.Legal) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (ex : exclusive I) (bracket : lo_<x.left.1 ∧ x.right.1<hi_) (run : ran_)
    {z} (m : z∈(live_).records) : Supplied d (fetch_ z) (answers_ z) (newPort z) := by
  cases z with
  | selected => exact fun _ => rfl
  | equality g =>
    by_cases inside : a₀<g.point.1 ∧ g.point.1<a₁
    · have mem : g.point∈inner_ := interior_of_lt
        (List.mem_filterMap.mpr ⟨_,m,rfl⟩) inside.2
      have eq : newPort (.equality g)=Reply.port d (items g.point).out := by
        simp only [endPort,ownerKey,crossingWord,crossingOf,Option.map_some,guardOf,publicEvent,
          published_at run mem,updated_at_inner faces run mem]
        rfl
      rw [eq]
      intro rest
      simp [sourceRef,requestAt,ownerKey,crossingOf,takeInside,inside.1,inside.2,PhaseRef.take]
    · rw [x.reuse_port ok legal gp ex bracket (List.mem_cons_of_mem _ m) inside]
      intro rest
      simp [sourceRef,requestAt,ownerKey,crossingOf,takeInside,inside,PhaseRef.take]

theorem WindowGeometry.attach_run (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (ok : I.Legal) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (ex : exclusive I) (bracket : lo_<x.left.1 ∧ x.right.1<hi_) (run : ran_)
    (stream : PhaseStream patch arr phaseWork) :
    let call := attach d (oldPort patch.low) packets_ enq_
    call.ret=some jobs_ ∧ call.time=20*(live_).records.length+2 := by
  have ready := attach_replies d fetch_ answers_ guards_ pub_ updates_ (live_)
    (fun _ m => x.supplied ok legal gp ex bracket run m)
  rw [requested _ _ stream.span,x.reuse_port ok legal gp ex bracket List.mem_cons_self (by simp)] at ready
  exact ready

end DCH.Merger.Physical.PaperReplace
