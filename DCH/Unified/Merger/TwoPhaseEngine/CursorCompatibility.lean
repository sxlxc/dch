module
public import DCH.Unified.Merger.TwoPhaseEngine.CursorBands
public import DCH.Unified.Merger.TwoPhaseEngine.CellProbe
import Mathlib.Tactic

/-! The intervals accepted by a fresh job are compared to the actual
boundary records left by opening. In particular, a vanished equality
cannot be reinterpreted by choosing a different column. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp Overlay Filter PhysMergerStep DisjointCoreTwoPhase ColumnRay Historical CutList
open scoped Classical

namespace Cursor

variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {i j : SiteEnd S V L} {a d : SiteEnd S T H}
  {bound : BoundRec} {high : Bool} {z : SiteData}

theorem same_point (col : i.point.1 = a.point.1) : i.point = a.point :=
  Prod.ext col ((site_height i).trans ((congrArg (roof (UpperChain S)) col).trans (site_height a).symm))

/-- The inner chain is unchanged. An equality record fixes the facing
inner edge and the outer line, so it still determines the same crossing. -/
theorem same_column (oldGP : GeneralPosition (S ∪ V : Finset Point)) (oldDis : Disjoint S V)
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (before : bound.matches τ high i) (after : bound.matches τ high a) :
    i.point.1 = a.point.1 := by
  cases i <;> cases a
  case selected.selected =>
    exact congrArg Prod.fst (before.2.1.symm.trans after.2.1)
  case selected.equality => exact Kind.noConfusion (before.1.symm.trans after.1)
  case equality.selected => exact Kind.noConfusion (before.1.symm.trans after.1)
  case equality.equality e f =>
    obtain ⟨_,left,l,ml,al,onl⟩ := before
    obtain ⟨_,right,r,mr,ar,onr⟩ := after
    obtain rfl := Option.some.inj ((show bound.line = some l from ml).symm.trans mr)
    have pair : (e.l,e.r) = (f.l,f.r) := by
      by_contra ne
      have eq := left.symm.trans right
      have x := e.edge.2.2.1
      have y := f.edge.2.2.1
      rcases edges_ordered upperVertex_x_injective e.edge f.edge ne with p|p <;>
        cases high <;> simp at eq <;> simp only [eq] at x p <;> linarith
    have one := (SpineCore.Init.Compare.equality_x oldGP oldDis e al onl).2
    rw [(Prod.mk.inj pair).1,(Prod.mk.inj pair).2] at one
    exact one.symm.trans (SpineCore.Init.Compare.equality_x gp dis f ar onr).2

/-- The geometric condition on a single old column is exact, independently
of whether its stored exit information can be reused. -/
theorem column_iff (u : Updated T (discretize T H) H i) :
    (∃ a : SiteEnd S T H, i.point.1 = a.point.1) ↔ u.current.inversions = 0 := by
  have same := u.point
  cases eq : u.current with
  | fixed a =>
    rw [eq] at same
    exact iff_of_true ⟨a,congrArg Prod.fst same.symm⟩ rfl
  | inverted p _ above =>
    rw [eq] at same
    change p = i.point at same
    refine iff_of_false ?_ (by change ¬(1:ℕ) = 0; decide)
    rintro ⟨a,col⟩
    rw [same,same_point col] at above
    exact above.not_ge (closure_iff_roof.mp (endpoint_mem a)).2

theorem changed_order (shrink : clippedRegion (upperClosure T) H ⊆ clippedRegion (upperClosure V) L)
    (ord : i.Ordered j) (lo : i.point.1 = a.point.1) (hi : j.point.1 = d.point.1) :
    a.Ordered d := by
  refine ⟨lo.symm.trans_lt (ord.1.trans_eq hi),?_⟩
  cases a with
  | equality => cases d <;> trivial
  | selected c =>
    cases d with
    | equality => trivial
    | selected k =>
      cases i with
      | equality e => exact (e.no_vertex c.rays.vertex lo.symm).elim
      | selected p =>
        cases j with
        | equality e => exact (e.no_vertex k.rays.vertex hi.symm).elim
        | selected q => exact still_separate p q c k (same_point lo) (same_point hi) ord.2 shrink

/-- Failure here concerns the two physical boundary records. Even a
different job at the same header would have to match both of them. -/
theorem lost_bound (oldGP : GeneralPosition (S ∪ V : Finset Point)) (oldDis : Disjoint S V)
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (before : bound.matches τ high i) (u : Updated T (discretize T H) H i)
    (lost : u.current.inversions ≠ 0) :
    ¬ ∃ a : SiteEnd S T H, bound.matches τ high a := by
  rintro ⟨a,after⟩
  exact lost ((column_iff u).mp ⟨a,same_column oldGP oldDis gp dis before after⟩)

open Refine

theorem lost_job (oldGP : GeneralPosition (S ∪ V : Finset Point)) (oldDis : Disjoint S V)
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (low : z.lo.matches τ false i) (high : z.hi.matches τ true j)
    (u : Updated T (discretize T H) H i) (v : Updated T (discretize T H) H j)
    (lost : u.current.inversions ≠ 0 ∨ v.current.inversions ≠ 0) :
    ¬ ∃ job : Job S T H, job.z = z ∧ job.z.lo.matches τ false job.a ∧ job.z.hi.matches τ true job.d := by
  rintro ⟨job,rfl,a,d⟩
  rcases lost with bad|bad
  · exact lost_bound oldGP oldDis gp dis low u bad ⟨_,a⟩
  exact lost_bound oldGP oldDis gp dis high v bad ⟨_,d⟩

end Cursor

end DCH.Unified.Merger.TwoPhaseEngine
