module
public import DCH.Unified.Merger.PhysMergerFinal.Border.SpineRetile
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineCore.Init SpineCore.Init.Axis SpineCore.Init.Cross TwoPhaseEngine
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Sequence
variable {x y : Data} {τ : Params} {I A : Inputs} {c : Columns}
  {d e f : Bool} {a b : ℝ} {z : SiteData} {us vs xs ys zs : List SiteData}
  {rows : List (Bool × SiteData)}

variable {g : SiteData → SiteData} {k : Columns} {l r : ℝ}

theorem all_lanes (xs : List SiteData) : xs.Perm (lane false xs ++ lane true xs) := by
  induction xs with
  | nil => exact .nil
  | cons z xs ih =>
    cases p : z.polarity
    · simpa [lane,p] using ih.cons z
    have eq := (ih.cons z).trans (List.perm_middle (a:=z) (l₁:=lane false xs) (l₂:=lane true xs)).symm
    simpa [lane,p] using eq

theorem exact_order (m : Model τ A I y k) (it : Interval k l r ys)
    (proj : ∀ d, (History.plain y d).Perm (lane d ys)) : spine y = ys := by
  have perm : (spine y).Perm ys := by
    have h := all_lanes (spine y)
    rw [←(path m).2 false,←(path m).2 true] at h
    exact (h.trans ((proj false).append (proj true))).trans (all_lanes ys).symm
  obtain ⟨p⟩ := m.strip false
  have one := m.tiles p
  have ord := one.ordered
  have two := retile it (fun z mem => ord.width z (perm.mem_iff.mpr mem))
  apply List.Perm.eq_of_pairwise _ one.sorted two.sorted perm
  intro u v mu mv uv vu
  exact ((ord.width u mu).not_ge (uv.trans
    ((ord.width v (perm.mem_iff.mpr mv)).le.trans vu))).elim

/-- A replacement window is uniquely determined by its physical members and
their left and right columns. The endpoints of the outside rows suffice. -/
theorem order_of_replacement {A' I' : Inputs}
    (old : Model τ A I x c) (current : Model τ A' I' y k)
    (src : spine x = us ++ (xs ++ vs)) (ne : xs ≠ [])
    (removed : Interval c a b xs) (inserted : Interval k a b ys)
    (stable : Preserved c k g (us ++ vs))
    (proj : ∀ d, (History.plain y d).Perm (lane d (us.map g ++ (ys ++ vs.map g)))) :
    spine y = us.map g ++ (ys ++ vs.map g) := by
  obtain ⟨p⟩ := old.strip false
  have tiles := old.tiles p
  rw [src] at tiles
  exact exact_order current (rebuilt tiles ne removed inserted stable) proj

end Sequence

end DCH.Unified.Merger.PhysMergerFinal.Border
