module

public import DCH.Merger.Machine.ReplaceBindCrossings
public import DCH.Merger.Machine.LostEqualityCrossIds

/-! Supply the birth records for bridge repair directly from the
interior callback run. The caller retains its registers across the
bridge preparation and crossing callbacks. -/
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

def crossReturn (t u : Mem) : Mem := ⟨t.reg,u.heap⟩

def publishedPairs (I : Inputs) (owners : Point→OwnerPair) (items : Point→Binding) (q : Point) :=
  if finiteTag q∈finiteTags I then owners q else (items q).owners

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

theorem finite_as_tag {z : Tagged} (mz : z∈finiteTags I) : finiteTag z.point=z := by
  have h := (Finset.mem_filter.mp mz).2
  cases z
  simp only [finiteTag,Tagged.mk.injEq,true_and]
  exact h.symm

theorem BridgeEntry.cross_payload (ent : BridgeEntry post prior v room) {z : Proposal}
    (pair : Sweep.SourcePair (post.chain false) (post.chain true) z) (i) : HasPayload v.heap (z.cells i) := by
  have member : ∃g,z.cells i∈post.chain g := by
    fin_cases i <;> first
    | exact ⟨false,pair.left.members.1⟩
    | exact ⟨false,pair.left.members.2⟩
    | exact ⟨true,pair.right.members.1⟩
    | exact ⟨true,pair.right.members.2⟩
  obtain ⟨g,m⟩ := member
  exact Chain.hasPayload (ent.scene.sources g).cells m

theorem BridgeEntry.cross_frame (prot : ent.ProtectedEvents dir addr) {ids} (al : Allocated v.heap u.heap ids) :
    ent.CertificateFrame result_ dir addr :=
  ⟨fun _ m f => site_read al (ent.public_live m) f,fun q g f _ => site_read al (ent.allRooms q g) f,
    fun z m f _ => site_read al (prot.event z m).1 f,fun _ => site_read al prot.directory.1 _,
    fun _ _ => rfl⟩

theorem WindowGeometry.cross_boundaries (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch)
    (stream : PhaseStream patch arr phaseWork) (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (prot : ent.ProtectedEvents dir addr)
    (located : ∀z∈finiteTags I,(owners z.point).publicId=addr z)
    (pair : ∀q∈inner_,Sweep.SourcePair (post.chain false) (post.chain true) (edges q))
    (hit : ∀q∈inner_,(edges q).edges.Meets q.1) (run : ran_) :
    ent.Boundaries result_ dir addr pub_ := by
  refine ⟨BridgeEntry.cross_frame prot run.alloc,fun _ => site_read run.alloc prot.directory.1 _,?_,?_⟩
  · intro z m
    simp only [publicEvent,publishedPairs,finite_as_tag m,m,↓reduceIte]
    exact located z m
  · intro z mz
    obtain ⟨q,mq,rfl,absent⟩ := (x.inner_births stream ok legal gp gp' ex ex' z).mp mz
    have miss : known_ q=none := by simp [knownOwners,absent]
    have fresh := run.issued mq miss (i:=(items q).owners.publicId) List.mem_cons_self
    have wr := (run.data q mq).new miss
    change (publishedPairs I owners items q).publicId∉v.heap.keys ∧
      BirthFaces u.heap post.chain (publishedPairs I owners items q).publicId q.1
    simp only [publishedPairs,absent,↓reduceIte]
    exact ⟨fresh,(support_faces wr (pair q mq) (hit q mq)).1⟩

end DCH.Merger.Physical.PaperReplace
