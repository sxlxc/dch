module

public import DCH.Merger.Machine.ReplaceAttachCrossings
public import DCH.Merger.Machine.LostEqualityResolvePackets

/-! Locate the old segment, request the two-edge crossings and zip
the replies into the ordered writer input. All three passes use the
same physical phase packets. -/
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
local notation "src_" stream => packetStream fetch_ (PhaseStream.margins stream) (PhaseStream.raw stream)

local notation "batchOut_" => Batch.mk (guards_ (ownerKey patch.low)) (guards_ (ownerKey patch.high)) jobs_
local notation "z_" => List.length patch.window.live.records
local notation "m_" => List.length patch.old.localPart.live.records
local notation "innerLen" => List.length inner_

theorem WindowGeometry.resolve_packets (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (stream : PhaseStream patch arr phaseWork)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (bracket : lo_<x.left.1 ∧ x.right.1<hi_) (idx : index_) (before : prior_)
    (ent : BridgeEntry post prior v room) (pair : ∀q∈inner_,Sweep.SourcePair (post.chain false) (post.chain true) (edges q))
    (hit : ∀q∈inner_,(edges q).edges.Meets q.1) :
    ∃stop oldRows u items cost ticks,
      Marks v.heap P (publicEvent owners) ((prev_).records.map ownerKey) oldRows ∧
      BatchResult d (headTo stop oldRows) stop v inner_ edges known_ u items cost ∧
      SourceStream.Resolve (src_ stream) d v u
        (Batch.mk (guardOf d selected (publishedPairs I owners items) (ownerKey patch.low))
          (guardOf d selected (publishedPairs I owners items) (ownerKey patch.high))
          (List.map (Draft.args (guardOf d selected (publishedPairs I owners items))
            (publicEvent (publishedPairs I owners items)))
            (drafts (updatedFaces lo_ hi_ faces (faceMap items)) (live_)))) ticks ∧
      ticks≤packetCost n z_ ∧ u.size=v.size+innerLen+3*(change_).card := by
  let low := oldPort patch.low
  let high := oldPort patch.high
  let req : Requests := ⟨low,high,packets_,(inner_).map (fun q => shells (edges q))⟩
  let start_ := prime v low.guard high.guard
  obtain ⟨w,k,split_,lookup,same,head,stop,_,_,_⟩ :=
    ResidentSites.locate patch start_ before.resident rfl rfl
  have marks := (w.markers (pub:=publicEvent owners) (split_ ▸ before.marks)).2.1
  have read_ : req.Probe v (headTo (rowHead w.after_) w.middle) (rowHead w.after_) :=
    ⟨k,lookup,same,head,stop⟩
  obtain ⟨u,items,cost,run,bill,sz⟩ := x.bind_crossings (s:=v) stream ok legal gp gp' ex ex' w.links marks
    idx.located idx.active hit (fun q m => ent.cross_payload (pair q m))
  have zip_ := x.attach_run (faces:=faces) (selected:=selected) ok legal gp ex bracket run stream
  obtain ⟨gather,bound⟩ := gather_packets orig_ (publicEvent owners) faces edges stream
  have left := x.reuse_port (faces:=faces) (selected:=selected) (owners:=owners) (items:=items)
    ok legal gp ex bracket List.mem_cons_self (by simp)
  have right := x.reuse_port (faces:=faces) (selected:=selected) (owners:=owners) (items:=items)
    ok legal gp ex bracket patch.window.live.last_record (by simp)
  let tick := (SourceStream.gather (src_ stream)).time+probeCost+cost+
    (attach d low packets_ ((inner_).map (fun q => (items q).out))).time+3
  refine ⟨rowHead w.after_,w.middle,u,items,cost,tick,marks,run,
    ⟨req,_,_,_,cost,gather,read_,run.run,zip_.1,congrArg EndPort.guard left,congrArg EndPort.guard right,rfl⟩,?_,sz⟩
  have attached : (attach d low packets_ ((inner_).map (fun q => (items q).out))).time=20*z_+2 := zip_.2
  unfold tick packetCost
  rw [attached]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add bound (Nat.le_refl _)) bill)
    (Nat.le_refl _)) (Nat.le_refl _)

end DCH.Merger.Physical.PaperReplace
