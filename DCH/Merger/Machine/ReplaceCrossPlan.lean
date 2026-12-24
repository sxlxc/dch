module

public import DCH.Merger.Machine.ReplaceFaceRegistry

/-! Assemble a publication plan from the input archive, its slot
layout and a run of the crossing callbacks. No new address map, birth
payload or successor separation proof is supplied by the caller. -/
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

structure IncidenceSpace (post : SplicePost was t I d p L root l r A B es xs slots)
    (room : Point→Bool→ℕ) (P : Set ℕ) (D : Set Point) (loc inc : Point→ℕ) : Prop where
  backed : ∀i∈P,∃q,i=room q true
  names : ∀q∈(J).points,loc q=post.loc q
  domain : ∀q∈(J).points,q∈D ∧ inc q=room q true
  unique : ∀x∈V∪T,∀y∈D,inc x=inc y → x=y
  inside : ∀q,inc q∈P
  outside : ∀q,loc q∉P
  clear : ∀i,post.publicRow i → i∉P
  other : ∀q,room q false∉P

local notation "reserved_" => IncidenceSpace post room P D loc inc
local notation "marks_" => Marks v.heap P (publicEvent owners) (patch.old.localPart.live.records.map ownerKey) oldRows
local notation "outputs_" => ent.Boundaries result_ dir addr pub_

theorem IncidenceSpace.live (space : reserved_) (ent : BridgeEntry post prior v room) :
    ∀i∈P,i∈v.heap.keys := by
  intro j m
  obtain ⟨q,rfl⟩ := space.backed _ m
  exact ent.allRooms q true

def WindowGeometry.cross_plan (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (stream : PhaseStream patch arr phaseWork)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (bracket : lo_<x.left.1 ∧ x.right.1<hi_)
    (idx : index_) (rows : registry_) (space : reserved_) (ent : BridgeEntry post prior v room)
    (pair : ∀q∈inner_,Sweep.SourcePair (post.chain false) (post.chain true) (edges q))
    (hit : ∀q∈inner_,(edges q).edges.Meets q.1) (run : ran_) : WindowPlan (I:=I) (d:=d) (p:=p) (L:=L) patch where
  toWindowGeometry := x
  faces := faces
  nextFaces := updates_
  pub := pub_
  wings := shared_faces patch faces (faceMap items)
  owner := guards_
  start := start
  P := P
  D := D
  loc := loc
  inc := inc
  cols := rows.cols
  cols' q := by
    unfold updatedFaces
    split
    · rfl
    · exact rows.cols q
  pubCols _ := rfl
  oldEdges := rows.edges
  newEdges := x.all_edges gp' ex' legal bracket rows.edges ent pair hit run
  unique := space.unique
  «private_» := space.inside
  public_ := space.outside
  separate := x.guards_unique stream ok legal gp gp' ex ex' idx run

theorem WindowGeometry.cross_layout (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (stream : PhaseStream patch arr phaseWork)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (gone : p∉(J).points) (bracket : lo_<x.left.1 ∧ x.right.1<hi_)
    (idx : index_) (rows : registry_) (space : reserved_) (prot : protected_)
    (pair : ∀q∈inner_,Sweep.SourcePair (post.chain false) (post.chain true) (edges q))
    (hit : ∀q∈inner_,(edges q).edges.Meets q.1) (run : ran_)
    (bb : outputs_) :
    QueueLayout (x.cross_plan stream ok legal gp gp' ex ex' bracket idx rows space ent pair hit run) post room dir addr priorRows := by
  have guard := fun z m => x.guard_ready stream ok legal gp gp' ex ex' idx run prot bb (z:=z) m
  refine ⟨idx.header.keep bb,fun w mw => (idx.sites w mw).keep bb,fun z m => (guard z m).1,
    fun z m h => (guard z m).2.1 (.tail _ h),?_,space.domain,space.clear,space.other,?_,?_⟩
  · intro g m
    exact (x.face_layout stream ok legal gp gp' ex ex' gone bracket rows prot pair hit run bb m).2
  · intro z mz h
    obtain ⟨q,eq⟩ := space.backed _ h
    exact (prot.event z mz).2.2.2.1 q true eq.symm
  · intro h
    obtain ⟨q,eq⟩ := space.backed _ h
    exact prot.directory.2.2.1 q true eq.symm

theorem WindowGeometry.cross_loaded (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (stream : PhaseStream patch arr phaseWork)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (gone : p∉(J).points) (bracket : lo_<x.left.1 ∧ x.right.1<hi_)
    (idx : index_) (rows : registry_) (space : reserved_) (prot : protected_)
    (pair : ∀q∈inner_,Sweep.SourcePair (post.chain false) (post.chain true) (edges q))
    (hit : ∀q∈inner_,(edges q).edges.Meets q.1) (run : ran_)
    (before : prior_) (markers : marks_) :
    let plan := x.cross_plan stream ok legal gp gp' ex ex' bracket idx rows space ent pair hit run
    plan.Loaded result_ priorRows ∧ ent.Boundaries result_ dir addr plan.pub ∧
      QueueLayout plan post room dir addr priorRows := by
  have bb := x.cross_boundaries stream ok legal gp gp' ex ex' prot idx.located pair hit run
  have lay := x.cross_layout stream ok legal gp gp' ex ex' gone bracket idx rows space prot pair hit run bb
  have alive := space.live ent
  have events := x.callback_markers stream ok legal gp gp' ex ex' run markers alive
  have kept := x.carry_sites ok legal gp ex before run
  refine ⟨⟨kept,lay.drafts_ready bb space.names space.backed ?_ events,
    fun _ m => base_live run.alloc (alive _ m),?_⟩,bb,lay⟩
  · intro g m
    exact (x.face_layout stream ok legal gp gp' ex ex' gone bracket rows prot pair hit run bb (window_key m)).1
  · intro z m
    obtain ⟨privateRow,separate,idle⟩ := x.guard_ready stream ok legal gp gp' ex ex' idx run prot bb
      (window_key (z:=z) (.tail _ m))
    refine ⟨idle,fun eq => separate (List.mem_cons.mpr (.inl eq)),?_⟩
    intro h
    obtain ⟨q,eq⟩ := space.backed _ h
    exact privateRow.2.1 q true eq.symm

end DCH.Merger.Physical.PaperReplace
