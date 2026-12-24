module

public import DCH.Merger.Machine.ReplaceRecordTrace

/-! From the raw phase records, including the two optional margins,
through comparison, bridge repair, publication and reporting. The cost
inequality uses the work of the same call, with an explicit allowance
for preceding work. Both edited directions use one program family. -/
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

variable {K : Finset Shortcut} {prevTab : CandidateTable (I.side d).toFinset}
  {nextTab : CandidateTable ((I.replace d p L).side d).toFinset}
  {rv : Opposite (K:=K) prevTab whole.bands} {rv' : Opposite (K:=K) nextTab after_.bands}
  {entry csp : ℕ} {plan : WindowPlan (I:=I) (d:=d) (p:=p) (L:=L) patch}
local notation "bornLen" => Finset.card (finiteTags (I.replace d p L) \ finiteTags I)

theorem WindowGeometry.return_packets (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (stream : PhaseStream patch arr phaseWork)
    (ent : BridgeEntry post prior v room) (rep : before_) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (packet : PublicBases I xs dir addr)
    (marks : CutMarks was v.heap A B p (atlas.data p) prior room)
    (bracket : lo_<x.left.1 ∧ x.right.1<hi_) (idx : index_) (rows : registry_) (space : reserved_) (before : prior_)
    (pair : ∀q∈inner_,Sweep.SourcePair (post.chain false) (post.chain true) (edges q))
    (hit : ∀q∈inner_,(edges q).edges.Meets q.1)
    (bill : PatchBudget (I:=I) (d:=d) (p:=p) (L:=L) patch rv rv' entry phaseWork csp)
    (scale previous : ℕ)
    (bounded : previous≤scale*prefixVolume entry phaseWork patch.old.localPart.live.records.length
      patch.window.live.records.length L.length) :
    let scale' := streamScale (callbackScale scale)
    ∃res loc,PacketReturn (src_ stream) patch post v priorRows room dir addr res loc ∧
      Dispatched edges patch post v start priorRows selected owners faces room dir addr res ∧
      previous+res.time+replacementPotential (J) d after_.selected (rv'.selections.image PointCertificate.origin)
        after_.energy rv'.energy csp scale'≤
      replacementPotential I d whole.selected (rv.selections.image PointCertificate.origin) whole.energy rv.energy csp scale'+
        replacementConstant csp scale'*(1+L.length+res.output.length) := by
  obtain ⟨_,tab⟩ := rep.ready
  have prot := ent.protected_events tab legal gp ex rep.events packet
  obtain ⟨stop,oldRows,u,items,cost,ticks,markers,run,execute,work,sz⟩ :=
    x.resolve_packets stream tab.legal legal gp gp' ex ex' bracket idx before ent pair hit
  obtain ⟨loaded,bounds,layout⟩ :=
    x.cross_loaded stream tab.legal legal gp gp' ex ex' gone bracket idx rows space prot pair hit run before markers
  have short : n≤phaseWork+168 := stream.length ▸ stream.paid
  have funded := prepaid_packets bounded short work
  obtain ⟨res,tableOut,output,time,peak⟩ :=
    loaded.return_call stream rep legal gone gp gp' ex ex' packet marks bounds layout bill
      (callbackScale scale) (previous+ticks) funded
  obtain ⟨ans,final_,report,used,state,sent⟩ := output.attach_packets execute work sz peak
  obtain ⟨w,_,feed,archive⟩ := output.archive
  let plan := x.cross_plan stream tab.legal legal gp gp' ex ex' bracket idx rows space ent pair hit run
  let tr : RecordTrace (I:=I) (d:=d) (p:=p) (L:=L) patch :=
    ⟨oldRows,stop,u,items,cost,edges,plan,w⟩
  refine ⟨ans,tableOut,final_,⟨tr,⟨pair,hit,run,rfl,rfl,rfl,rfl,rfl,bracket,space,layout,feed,?_⟩,rfl,sent⟩,?_⟩
  · rw [state];exact archive
  rw [report]
  rw [Nat.add_assoc previous ticks] at time
  exact (Nat.add_le_add (Nat.add_le_add_left used previous) (Nat.le_refl _)).trans time

end DCH.Merger.Physical.PaperReplace
