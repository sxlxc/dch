module

public import DCH.Hull.ChartSlotCompanionRefresh
public import DCH.Hull.ChartSlotGroveFamily
import Mathlib.Tactic

/-! Check the extractor threshold and expose the current upper cache directly on a represented chart pair. -/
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

include q in
theorem counts (ext : Extends K J) : Counts J root child leaf (S∪T) ∅ := by
  have lo := congrArg List.length q.fork.lowerHull.points
  have hi := congrArg List.length q.fork.upperHull.points
  rw [List.length_map] at lo hi
  constructor
  · simp [FingerTree.Code.read,ext _ _ q.parent.data,JoinLevel.header,Function.update]
  · simp [FingerTree.Code.read,ext _ _ q.parent.data,JoinLevel.header,Function.update]
  · simp [FingerTree.Code.read,ext _ _ q.lowerLevel.data,JoinLevel.header,Function.update,lo]
  · simpa using Merger.Physical.SourceSplice.Extends.read ext q.extractor.count
  · simp [FingerTree.Code.read,ext _ _ q.parent.data,JoinLevel.header,Function.update,hi]

theorem initial_need : needsExtraction S ∅ ↔ S.Nonempty := by
  simp only [needsExtraction,Finset.card_empty,Finset.union_empty]
  constructor
  · intro h
    have : 0 < (vertexFinset S).card := by omega
    obtain ⟨p,hp⟩ := Finset.card_pos.mp this
    exact ⟨p,upperVertices_subset _ (mem_vertexFinset.mp hp)⟩
  rintro ⟨p,hp⟩
  obtain ⟨q,hq,_⟩ := upperChain_xcover hp
  have := Finset.card_pos.mpr (show (vertexFinset S).Nonempty from
    ⟨q,mem_vertexFinset.mpr (mem_upperChain.mp hq)⟩)
  omega

include q in
theorem test (ext : Extends K m.heap) (arg : m.reg 12=.ptr root) :
    operands.exec m=some (loaded m child leaf (S∪T) ∅) ∧
    (Comparison.less 5 7).target (loaded m child leaf (S∪T) ∅)=
      some (decide (S∪T).Nonempty) := by
  simpa only [initial_need] using operands_exec m arg (q.counts ext)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
