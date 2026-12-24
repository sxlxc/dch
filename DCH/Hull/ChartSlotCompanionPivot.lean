module

public import DCH.Hull.ChartSlotCompanionParent
public import DCH.Hull.ChartSlotGrovePortalPrivate
public import DCH.Hull.ChartSlotGroveIndexAddress
import Mathlib.Tactic

/-! A detached pivot is excluded from the reclamation set by the source points and the private header tags. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
open PointerMachine HeapFrame JoinDelete JoinDelete.Physical ExtractorGate
open Merger.Physical (Cell Extends)
open Merger.Physical.SourceSplice (setField set_read set_keys Thread)
open Merger.Physical.SharedHandle (Creation.Ready)
open Merger.Physical.SharedHandle.Alignment (Item locate addresses)
open scoped Classical

variable {H K J L : Rows 9} {A B : List Cell} {d : JoinDelete.Physical.Directory}
  {S T : Finset Point} {l r child leaf root : ℕ} {m : ExtractorMove.Mem}
variable (q : Mounted H K d S T A B l r child leaf root)

open Merger.Physical (head Chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {X : List Cell} {s : ExtractorMove.Mem} {pivot : Cell}

open Grove.Prepare (PublicHeader)
variable {i : ℕ} {c : Cell}

open Grove.Prepare (PayloadAt TaggedRow)
open Grove.Prepare.Operand.Index (Indexed cache_address)
open JoinDelete.Physical.ForkPath (Detached Packet)
variable {p : Point} {w : Word} {ps : List Point}

theorem base_kept (ext : Extends K m.heap) (index : Grove.Prepare.Operand.Index.Indexed q)
    (payload : Merger.Physical.Base m.heap c) : Merger.Physical.Base (q.kept m) c := by
  obtain ⟨r,rd,x,y⟩ := payload
  have off : c.base∉q.gone := by
    intro hit
    have mem := q.gone_subset hit
    obtain ⟨v,lk⟩ := Finmap.mem_iff.mp (q.upper_live mem)
    have read : Wire.word K c.base 0=some (.scalar c.point.1) := by
      cases Option.some.inj ((ext _ _ lk).symm.trans rd)
      exact Option.map_eq_some_iff.mpr ⟨_,lk,x⟩
    exact cache_address q.currentImage.upperCache index.upper_zero mem _ read
  have zero : FingerTree.Code.read (q.kept m) c.base 0=some (.scalar c.point.1) := by
    rw [q.kept_read ext off]
    simp [FingerTree.Code.read,rd,x]
  obtain ⟨v,lk,xx⟩ := Option.map_eq_some_iff.mp zero
  refine ⟨v,lk,xx,?_⟩
  have one := q.kept_read ext off 1
  simpa [FingerTree.Code.read,lk,rd,y] using one

theorem detached_kept (ext : Extends K m.heap) (index : Grove.Prepare.Operand.Index.Indexed q)
    (old : Detached d m.heap p i) (absent : p∉S∪T) :
    Detached d (q.kept m) p i ∧ i≠root ∧ i≠leaf := by
  have cell : PayloadAt m.heap i p := by
    obtain ⟨v,lk,x,y⟩ := old.payload.2
    exact ⟨_,old.payload.1,Option.map_eq_some_iff.mpr ⟨_,lk,x⟩,Option.map_eq_some_iff.mpr ⟨_,lk,y⟩⟩
  have off : i∉q.gone := by
    intro hit
    have tag : TaggedRow m.heap i p := .inl cell
    have inside := tag.private_ q.currentImage.upperCache ext index.upper_zero index.upper_empty
      (q.gone_subset hit)
    change p∈(UpperChain (S∪T)).toFinset∪(UpperChain ∅).toFinset at inside
    exact absent ((Finset.mem_union.mp inside).elim
      (fun a => upperVertices_subset _ (mem_upperChain.mp (List.mem_toFinset.mp a)))
      (fun a => (Finset.notMem_empty p (upperVertices_subset _
        (mem_upperChain.mp (List.mem_toFinset.mp a)))).elim))
  refine ⟨⟨⟨?_,q.base_kept ext index old.payload.2⟩,?_⟩,?_,?_⟩
  · rw [q.kept_read ext off]
    simpa using old.payload.1
  · rw [q.kept_read ext off]
    simp [old.bottom]
  · intro eq
    obtain ⟨b,ptr,x,_⟩ := cell
    have top : Wire.word m.heap root 0=some (.ptr q.fork.topDir) :=
      Option.map_eq_some_iff.mpr ⟨_,ext _ _ q.parent.data,rfl⟩
    rw [eq,top] at ptr
    cases Word.ptr.inj (Option.some.inj ptr)
    cases Option.some.inj (x.symm.trans (Merger.Physical.SourceSplice.Extends.read ext
      (index.upper_zero _ List.mem_cons_self)))
  · intro eq
    obtain ⟨b,ptr,_⟩ := cell
    have leaf_ : Wire.word m.heap leaf 0=some .nil :=
      Option.map_eq_some_iff.mpr ⟨_,ext _ _ q.extractor.header,rfl⟩
    rw [eq,leaf_] at ptr
    cases Option.some.inj ptr

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
