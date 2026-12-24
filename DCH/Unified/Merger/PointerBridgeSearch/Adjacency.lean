module

public import DCH.Unified.Merger.PointerBridgeSearch.Patch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PointerBridgeSearch
open Filter DCH DCH.PointerMachine DCH.Merger SymbolicBridgeSearch
open PerturbCmp (activePool decidePred polyCmpX predClock)
open scoped Classical

namespace Patch

variable {p : Patch} {a b : ℕ → ℕ} {C D : SymSearchChain} {j k : Links}
    {i : ℕ} {h : HeapFrame.Rows 10}

theorem Splices.prev (sp : p.Splices a C j b D k) (hi : i < D.length)
    (keep : p.kept i) (ne : i ≠ p.cut+p.added) :
    (if i = 0 then Word.nil else .ptr (b (i-1))) =
      (if p.old i = 0 then .nil else .ptr (a (p.old i-1))) := by
  unfold kept at keep
  by_cases zero : i = 0
  · have hz : p.old i = 0 := by unfold old; split <;> omega
    rw [ite_eq_left zero,ite_eq_left hz]
  have pos : p.old i ≠ 0 := by unfold old; split <;> omega
  have eq : p.old (i-1) = p.old i - 1 := by unfold old; split_ifs <;> omega
  rw [ite_eq_right zero,ite_eq_right pos,(sp.same (i-1) (by omega) (by unfold kept; omega)).1,eq]

theorem Splices.next (sp : p.Splices a C j b D k) (hi : i < D.length)
    (keep : p.kept i) (ne : i+1 ≠ p.cut) :
    (if i+1 = D.length then Word.nil else .ptr (b (i+1))) =
      (if p.old i+1 = C.length then .nil else .ptr (a (p.old i+1))) := by
  have := sp.fits
  have len := sp.length
  unfold kept at keep
  have last : i+1 = D.length ↔ p.old i+1 = C.length := by unfold old; split <;> omega
  by_cases e : i+1 = D.length
  · rw [ite_eq_left e,ite_eq_left (last.mp e)]
  have eq : p.old (i+1) = p.old i + 1 := by unfold old; split_ifs <;> omega
  rw [ite_eq_right e,ite_eq_right (mt last.mpr e),(sp.same (i+1) (by omega) (by unfold kept; omega)).1,eq]

end Patch

end DCH.Unified.Merger.PointerBridgeSearch
end
