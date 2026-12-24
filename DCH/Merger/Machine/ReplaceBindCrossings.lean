module

public import DCH.Merger.Machine.ReplaceInnerTags

/-! Execute all interior events against the original archive. The old
marker list supplies the column and reference on a hit. Allocation
preserves the actual bounded walk throughout the pass. -/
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

def publicEvent (owners : Point→OwnerPair) (q : Point) : EndRow := ⟨(owners q).publicId,q.1,none⟩

theorem WindowGeometry.cross_entry (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch)
    (stream : PhaseStream patch arr phaseWork) (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (seg : Segment s.heap stop oldRows)
    (markers : Marks s.heap P (publicEvent owners) ((prev_).records.map ownerKey) oldRows)
    (located : ∀z∈finiteTags I,(owners z.point).publicId=addr z)
    (active : ∀z∈finiteTags I,(owners z.point).Active s.heap)
    (hit : ∀q∈inner_,(edges q).edges.Meets q.1)
    (payload : ∀q∈inner_,∀i,HasPayload s.heap ((edges q).cells i)) {q : Point} (m : q∈inner_) :
    CrossEntry s.heap cur_ stop q (edges q) (known_ q) := by
  have mem := interior_right m
  refine ⟨hit q m,payload q m,?_,?_⟩
  · intro o mo
    unfold knownOwners at mo
    split at mo
    · rename_i old_
      have id := Option.some.inj mo
      subst o
      have prev := (x.repeated ok legal gp gp' ex ex' mem).mpr old_
      obtain ⟨_,col,ref⟩ := markers.crossing (fun _ => rfl) prev
      exact ⟨active _ old_,col,ref⟩
    · cases mo
  · intro k ids al
    obtain ⟨pos,rel⟩ := (edges q).edges.homogeneous (hit q m)
    have seek := x.seek (s:=⟨s.reg,k⟩) stream ok legal gp gp' ex ex' (Segment.allocated al seg)
      (Marks.allocated al markers) (fun _ => rfl) located mem pos rel
    refine ⟨seek.1.trans ?_,seek.2⟩
    unfold knownOwners
    split
    · rename_i old_
      exact congrArg (fun i => some (some i)) (located _ old_).symm
    · rfl

theorem WindowGeometry.bind_crossings (x : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) patch)
    (stream : PhaseStream patch arr phaseWork) (ok : I.Legal) (legal : LegalReplace I d p L) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (seg : Segment s.heap stop oldRows)
    (markers : Marks s.heap P (publicEvent owners) ((prev_).records.map ownerKey) oldRows)
    (located : ∀z∈finiteTags I,(owners z.point).publicId=addr z)
    (active : ∀z∈finiteTags I,(owners z.point).Active s.heap)
    (hit : ∀q∈inner_,(edges q).edges.Meets q.1)
    (payload : ∀q∈inner_,∀i,HasPayload s.heap ((edges q).cells i)) :
    ∃u items cost,BatchResult d cur_ stop s inner_ edges known_ u items cost ∧
      cost≤batchCost patch.window.live.records.length ∧
      u.size=s.size+(inner_).length+3*(change_).card := by
  have entry := fun q m => x.cross_entry stream ok legal gp gp' ex ex' seg markers located active hit payload (q:=q) m
  obtain ⟨u,items,cost,done⟩ := cross_batch s d (interior_nodup _ stream.span) entry
  refine ⟨u,items,cost,done,done.bill.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (interior_le _)) (Nat.le_refl _)),?_⟩
  rw [done.size,x.count_births stream ok legal gp gp' ex ex']

end DCH.Merger.Physical.PaperReplace
