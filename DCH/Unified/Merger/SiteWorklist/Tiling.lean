module

public import DCH.Unified.Merger.SiteWorklist.Children
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

open DCH.Merger DCH.Merger.Overlay Set

namespace Atlas
variable {S T U : Finset Point} {H : Finset Shortcut} {d : Atlas S T H}
    {base : Rows 10} {xs ys : List Site} {bill : ℕ} {l r : ℝ}

inductive Cover (d : Atlas S T H) : ℝ → ℝ → List Site → Prop
  | nil (l : ℝ) : Cover d l l []
  | cons {x : Site} {xs : List Site} {r : ℝ} (fit : d.Fits x) (tail : Cover d (d.right x).point.1 r xs) :
      Cover d (d.left x).point.1 r (x::xs)

theorem Cover.span (cov : d.Cover l r xs) : l ≤ r := by
  induction cov with
  | nil => exact le_rfl
  | cons fit _ ih => exact fit.order.1.le.trans ih

theorem tiling (agr : d.Agreement base) (trace : Refinement base xs ys bill)
    (cov : d.Cover l r xs) (model : RoofSite S T U H l r) :
    SiteBand.Tiling U l r (ys.map d.band) := by
  induction trace generalizing l r with
  | done => cases cov; exact .nil _
  | @step x xs kids bands result bill ch more ih =>
    cases cov with
    | cons fit tail =>
      cases ch with
      | @pause c s z ready covered =>
        have gap := fit.gap (agr.tests _ fit _ ready) covered
        have localRoof := model.restrict le_rfl tail.span
        have child := ih tail (model.restrict fit.order.1.le le_rfl)
        exact .cons (d.band (paused x s z))
          ⟨gap,fun _ hx => localRoof.normal_polarity gap.some hx⟩ fit.order.1 child
      | @split c s i p q j v m ready hit idx _ _ proj =>
        obtain ⟨a,b⟩ := agr.children fit ready hit idx proj s p q j
        exact ih (.cons a (.cons b tail)) model

theorem certified_runs {s : Memory} (a : d.Aligned base) (model : RoofSite S T U H l r)
    (cov : d.Cover l r xs) (ok : ∀ x ∈ xs, d.CanQuery base x)
    (rep : WorklistRep base ((view s).reg 32) xs s.heap)
    (width : l < r) (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T))
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (spans : ∀ x ∈ Icc l r, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x) :
    ∃ t result work bill,
      refineProtectedRoutine.Runs s t work (s.size+protectedSpace*(1+mass xs)) ∧
      WorklistRep base ((view t).reg 34) result.reverse t.heap ∧
      Refinement base xs result bill ∧ (∀ y ∈ result, y.cell.closed = true) ∧
      SiteBand.Tiling U l r (result.map d.band) ∧
      (∀ z : Point, z.1 ∈ Icc l r →
        ((∃ e ∈ (result.map d.band).flatMap SiteBand.handles, e.point = z) ↔
          z ∈ upperHull S ∧ z ∈ upperHull T)) ∧
      work + rate*reserve result ≤ rate*reserve xs + bill + 5 := by
  obtain ⟨t,result,w,b,go,_,post,trace,closed,price⟩ :=
    refineProtectedRoutine_runs a.rules rep ok
  have tile := tiling a.toAgreement trace cov model
  exact ⟨t,result,w,b,go,post,trace,closed,tile,
    fun _ h => tile.exact_equalities model width cuts gp dis spans h,price⟩

end Atlas

end DCH.Unified.Merger.SiteWorklist
