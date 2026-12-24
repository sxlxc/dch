module

public import DCH.Merger.RimGates
import Mathlib.Tactic

/-! A left and a right witness suffice for the two-direction
creation hypothesis. Extremizing over the gate columns is a proof about
the sweep output, with no search in the update routine. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex Seeding Exchange
open scoped Classical

namespace Rim
variable {S T : Finset Point} {l r p q x y : Point} {t : ℝ}

theorem Nested.crossed (h : Nested S T l r) (gp : GeneralPosition (S∪T : Finset Point))
    (dis : Disjoint S T) {a b : ℝ} (first : a∈columns S T) (last : b∈columns S T)
    (lt : a<b) : Crossed S T := by
  have ne : (columns S T).Nonempty := ⟨a,first⟩
  obtain ⟨e,lo⟩ := hit gp dis ((columns S T).min'_mem ne)
  obtain ⟨f,hi⟩ := hit gp dis ((columns S T).max'_mem ne)
  obtain ⟨c,cl⟩ := h.dual gp dis e
  obtain ⟨d,dr⟩ := h.dual gp dis f
  refine ⟨e,f,c,d,cl,dr,?_,?_,?_⟩
  · rw [lo,hi]
    exact ((Finset.min'_le _ _ first).trans_lt lt).trans_le (Finset.le_max' _ _ last)
  · intro z
    have m := h.column gp dis z.front (facing z)
    rw [lo,hi]
    exact ⟨Finset.min'_le _ _ m,Finset.le_max' _ _ m⟩
  · intro z
    have m := h.column gp dis (facing z) z.front
    rw [lo,hi]
    exact ⟨Finset.min'_le _ _ m,Finset.le_max' _ _ m⟩

theorem turn (h : Crossed S T) : Crossed T S := by
  obtain ⟨e,f,c,d,cl,dr,lt,a,b⟩ := h
  refine ⟨c,d,e,f,cl.symm,dr.symm,?_,?_,?_⟩
  · rwa [cl,dr]
  · rwa [cl,dr]
  · rwa [cl,dr]

end Rim

end DCH.Merger
