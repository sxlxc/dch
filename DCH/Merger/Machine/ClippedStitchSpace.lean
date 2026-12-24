module

public import DCH.Merger.Machine.ClippedSampleRelease
import Mathlib.Tactic

/-! Exact live space of a completed sample reclamation pass. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup
open PointerMachine FingerTree.Code BridgeCode SourceSplice Capture
open scoped Classical

theorem garbage_length {xs ys : List ℕ} (unique : xs.Nodup) (sub : ys.Sublist xs) :
    (garbage xs ys).length+ys.length=xs.length := by
  have ids : (garbage xs ys).toFinset=xs.toFinset \ ys.toFinset := by ext i;simp [garbage]
  have inner : ys.toFinset⊆xs.toFinset := fun _ m => List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp m))
  have count := Finset.card_sdiff_add_card_eq_card inner
  have gd : (garbage xs ys).Nodup := unique.filter _
  rw [←ids,List.toFinset_card_of_nodup gd,List.toFinset_card_of_nodup (unique.sublist sub),List.toFinset_card_of_nodup unique] at count
  exact count

theorem reclaimed_space {h : Storage} (xs : List ℕ) (unique : xs.Nodup) (live : ∀i∈xs,i∈h.keys) :
    (eraseAll h xs).keys.card+xs.length=h.keys.card := by
  have subset : xs.toFinset⊆h.keys := fun a mem => live a (List.mem_toFinset.mp mem)
  simpa only [eraseAll_keys,List.toFinset_card_of_nodup unique] using Finset.card_sdiff_add_card_eq_card subset

end DCH.Merger.Physical.PaperReplace.ClippedLookup
