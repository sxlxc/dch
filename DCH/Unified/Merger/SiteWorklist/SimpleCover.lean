module

public import DCH.Unified.Merger.SiteWorklist.Simple
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

open Active DCH.Merger Set
variable {S T U : Finset Point} {H K : Finset Shortcut} {read : Decoder S T H}
  {d : Atlas S T H} {base f : Rows 10} {xs ys : List Site} {bill : ℕ} {l r : ℝ}

namespace Atlas
open DCH.Merger.Overlay

def RayAgreement (d : Atlas S T H) (base : Rows 10) :=
  ∀ x, d.Fits x → ∀ e : Ray.Exit, e.Stored base x →
    d.Fits (e.update x) ∧ (d.left (e.update x)).point.1 = (d.left x).point.1 ∧
      (d.right (e.update x)).point.1 = (d.right x).point.1

theorem simple_tiling (agr : d.Agreement base) (rays : d.RayAgreement base)
    (tr : Simple d base xs ys) (cov : d.Cover l r xs) (model : RoofSite S T U H l r) :
    SiteBand.Tiling U l r (ys.map d.band) := by
  induction tr generalizing l r with
  | done => cases cov;exact .nil _
  | @ray x xs ys e st _ ih =>
    cases cov with
    | cons fit tail =>
      obtain ⟨a,b,c⟩ := rays x fit e st
      apply ih _ model
      rw [← b]
      exact .cons a (by rw [c];exact tail)
  | @finish x xs ys w gap _ ih =>
    cases cov with
    | cons fit tail =>
      have localRoof := model.restrict le_rfl tail.span
      exact .cons (d.band (archived x w))
        ⟨gap,fun _ hx => localRoof.normal_polarity gap.some hx⟩ fit.order.1
        (ih tail (model.restrict fit.order.1.le le_rfl))
  | @probe x xs ys kids bands ch _ ih =>
    cases cov with
    | cons fit tail =>
      cases ch with
      | @pause c s z ready covered =>
        have gap := fit.gap (agr.tests _ fit _ ready) covered
        have localRoof := model.restrict le_rfl tail.span
        exact .cons (d.band (paused x s z))
          ⟨gap,fun _ hx => localRoof.normal_polarity gap.some hx⟩ fit.order.1
          (ih tail (model.restrict fit.order.1.le le_rfl))
      | @split c s i p q j v m ready hit idx _ _ proj =>
        obtain ⟨a,b⟩ := agr.children fit ready hit idx proj s p q j
        exact ih (.cons a (.cons b tail)) model

theorem simple_block {x : Site} (env : d.Environment U base) (rays : d.RayAgreement base)
    (bl : d.Block U x) (tr : Simple d base [x] ys) :
    SiteBand.Tiling U (d.left x).point.1 (d.right x).point.1 (ys.map d.band) ∧
    ∀ z : Point, z.1 ∈ Icc (d.left x).point.1 (d.right x).point.1 →
      z ∈ upperHull S → z ∈ upperHull T → z ∈ d.events ys := by
  have tile := simple_tiling env.agreement rays tr (.cons bl.1 (.nil _)) bl.2.1
  exact ⟨tile,fun _ h a b => List.mem_map.mpr ((tile.exact_equalities bl.2.1 bl.1.order.1
    env.cuts env.gp env.dis bl.2.2 h).mpr ⟨a,b⟩)⟩

end Atlas

end DCH.Unified.Merger.SiteWorklist
