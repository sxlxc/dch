module

public import DCH.Merger.Machine.ReplaceGuardEvents

/-! Before the callback run the archive owns selected-point slots
and both cells of each old finite event. Existing private slots remain
private since births use fresh addresses. -/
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

structure ReservedRow (post : SplicePost was t I d p L root l r A B es xs slots)
    (v : Mem) (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) (j : ℕ) : Prop where
  live : j∈v.heap.keys
  public_ : ¬post.publicRow j
  rooms : ∀q g,room q g≠j
  directory : j≠dir
  events : ∀z∈I.eventSet,j≠addr z

def registered (I : Inputs) (d : Bool) : SiteKey→Prop
  | .inl q => q∈(I.side (!d)).toFinset
  | .inr q => finiteTag q∈finiteTags I

structure GuardRegistry (post : SplicePost was t I d p L root l r A B es xs slots)
    (v : Mem) (room : Point→Bool→ℕ) (dir : ℕ) (addr : Tagged→ℕ) (start : ℕ) (priorRows : List SiteRow)
    (selected : Point→ℕ) (owners : Point→OwnerPair) : Prop where
  header : ReservedRow post v room dir addr start
  sites : ∀row∈priorRows,ReservedRow post v room dir addr row.addr
  located : ∀z∈finiteTags I,(owners z.point).publicId=addr z
  active : ∀z∈finiteTags I,(owners z.point).Active v.heap
  cells : ∀k,registered I d k → ReservedRow post v room dir addr (guardOf d selected owners k)
  idle : ∀k,registered I d k → read v.heap (guardOf d selected owners k) 0=some .nil
  separate : ∀k,registered I d k → guardOf d selected owners k∉start::priorRows.map SiteRow.addr
  unique : ∀k,registered I d k → ∀j,registered I d j →
    guardOf d selected owners k=guardOf d selected owners j → k=j

local notation "index_" => GuardRegistry post v room dir addr start priorRows selected owners
local notation "orig_" => guardOf d selected owners
local notation "protected_" => ent.ProtectedEvents dir addr
local notation "freshIds_" => batchIds known_ items inner_
local notation "private_" => post.archivePrivate room dir addr pub_

theorem ReservedRow.keep {j} (row : ReservedRow post v room dir addr j) (bb : ent.Boundaries result_ dir addr pub_) :
    private_ j :=
  ⟨row.public_,row.rooms,row.directory,row.events,fun z m eq => (bb.born z m).1 (eq ▸ row.live)⟩

theorem ReservedRow.off_P {j} (row : ReservedRow post v room dir addr j) (slots_ : ∀i∈P,∃q,i=room q true) :
    j∉P := by
  intro m
  obtain ⟨q,eq⟩ := slots_ _ m
  exact row.rooms q true eq.symm

theorem WindowGeometry.issued_private (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch) (stream : PhaseStream patch arr phaseWork)
    (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (prot : protected_) (run : ran_) {q j} (m : q∈inner_)
    (mem : j=(items q).face.addr ∨ known_ q=none ∧ j=(items q).owners.cell d) :
    j∉v.heap.keys ∧ private_ j := by
  have fresh : j∉v.heap.keys := by
    rcases mem with rfl|⟨absent,rfl⟩
    · exact run.face_new m
    · exact run.fresh m (run.cell_member absent)
  refine ⟨fresh,fun hit => fresh (ent.public_live hit),fun p g eq => fresh (eq ▸ ent.allRooms p g),
    fun eq => fresh (eq.symm ▸ prot.directory.1),fun z mz eq => fresh (eq.symm ▸ (prot.event z mz).1),?_⟩
  intro z mz
  obtain ⟨r,mr,rfl,absent⟩ := (x.inner_births stream ok legal gp gp' ex ex' z).mp mz
  have new : known_ r=none := by simp [knownOwners,absent]
  change j≠(publishedPairs I owners items r).publicId
  rw [published_at run mr]
  exact run.off_public m mr new mem

theorem GuardRegistry.resident (idx : index_) {j} (m : j∈start::priorRows.map SiteRow.addr) :
    j∈v.heap.keys := by
  rcases List.mem_cons.mp m with rfl|m
  · exact idx.header.live
  obtain ⟨row,mr,rfl⟩ := List.mem_map.mp m
  exact (idx.sites _ mr).live

end DCH.Merger.Physical.PaperReplace
