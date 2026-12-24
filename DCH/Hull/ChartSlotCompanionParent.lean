module

public import DCH.Hull.ChartSlotCompanionChild
import Mathlib.Tactic

/-! The parent header, cleaned public links and caller return values as required by extractor publication. -/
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

theorem kept_saved (ext : Extends K m.heap) (own : Owners H d leaf (S∪T))
    {i : ℕ} (ptr : m.reg 2=.ptr i) :
    SavedParent (q.kept m) root leaf q.fork.upper.length i (m.reg 0) q.fork.upper := by
  have apart : root≠leaf := by
    have := q.fork.ownsNodes.1
    simp at this
    exact this.1.2
  refine ⟨?_,?_,?_,⟨none,?_⟩,apart,fun _ => none,?_,?_⟩
  · rw [q.kept_read ext q.parent_off]
    simp [FingerTree.Code.read,ext _ _ q.parent.data,JoinLevel.header,Function.update]
  · simp [q.kept_read ext q.parent_off]
  · simp [q.kept_read ext q.parent_off,ptr]
  · rw [q.kept_read ext q.leaf_off]
    simp [FingerTree.Code.read,ext _ _ q.extractor.header,JoinFork.emptyRow,JoinLevel.blank,
      Merger.Physical.SourceSplice.ptr,Function.update]
  · intro c hc
    refine ⟨?_,by simp⟩
    rw [q.kept_read ext (q.upper_off hc)]
    simp [List.mem_map_of_mem (f:=Cell.addr) hc,Merger.Physical.SourceSplice.ptr]
  intro c hc j hj
  have sep (h : j∈[root,child,leaf]) : False := by
    simp at hj
    rcases hj with rfl|rfl
    · exact q.fork.headerApart h
        (List.mem_map_of_mem (List.mem_append_right _ hc))
    have hit : c.point∈S∪T :=
      upperVertices_subset _ (mem_upperChain.mp
        (q.fork.upperHull.points ▸ List.mem_map_of_mem hc))
    obtain ⟨r,rd,_⟩ := own _ hit
    rw [←q.fork.upperHull.handles _ hc] at rd
    exact q.fresh_ _ (q.header h) (Finmap.mem_of_lookup_eq_some rd)
  exact ⟨fun e => sep (by simp [e]),fun e => sep (by simp [e])⟩

theorem kept_results (ext : Extends K m.heap) (own : Owners H d leaf (S∪T))
    (count : Counted H l) :
    ∃left,Thread (q.kept m) child left ∧ JoinVisibility.HullList d (q.kept m) (S∪T) left ∧
      Thread (q.kept m) root q.fork.upper ∧
      (∀ c∈q.fork.upper,c.base=d.base c.point) ∧
      ∀ c∈q.fork.upper,FingerTree.Code.read (q.kept m) c.addr 2=some (.ptr root) := by
  obtain ⟨low,hull⟩ := q.kept_lower ext own count
  refine ⟨_,low.level,hull,q.kept_upper ext own,q.fork.upperHull.handles,?_⟩
  intro c hc
  rw [q.kept_read ext (q.upper_off hc)]
  simpa using Merger.Physical.SourceSplice.Extends.read ext (q.high _ hc).2

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
