module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ExitLines
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Keys
import Mathlib.Tactic

/-! A selected stationary exit never uses the single-point wall encoding.
Both stationary descriptors are therefore readable from the active pairs
and their guards, even after a defining point has been removed. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}


open Launch (oldInner oldOuter)
open DCH.JoinDelete.Physical (Directory)
open Stamp (GuardedArchive)

theorem walls (tags : TaggedCuts w.x) : Refresh.Walls w := by
  intro z mem back kind line stored wall d md
  exfalso
  have logic := (before w).logical
  obtain ⟨τ,⟨ctx,_,_,_,_,_,order,_⟩,pad,sep⟩ :=
    (w.ordered.and ((TieBookWrapper.padded logic.legal K).and
      (tips_separate logic tags b d.point))).exists
  obtain ⟨i,j,lo,ord,hi,low,high,_⟩ := order.stationary_band mem
  have bounds := interval ord back
  have inside := Historical.span_before ctx.fr.shrink
    (ctx.fr.domain _ ⟨lo.trans bounds.1,bounds.2.trans hi⟩).2
  have matched : (boundary z back).matches τ back (if back then j else i) := by
    cases back
    · exact low
    exact high
  cases eq : (if back then j else i) with
  | equality =>
    rw [eq] at matched
    exact Kind.noConfusion (kind.symm.trans matched.1)
  | selected c =>
    rw [eq] at matched
    have span : InnerSpan (UpperChain (oldOuter w τ)) (Fixed.facing c back).1 := by
      cases back
      · change i = .selected c at eq
        rw [eq] at inside
        exact inside
      change j = .selected c at eq
      rw [eq] at inside
      exact inside
    obtain ⟨_,_,l,ml,edge,_,a,ma,hit⟩ := matched
    obtain rfl := Option.some.inj ((show (boundary z back).line = some l from ml).symm.trans stored)
    obtain rfl := Option.some.inj ((show l.hitA = some a from ma).symm.trans md)
    rw [wall] at hit
    have x : (Fixed.facing c back).1 = (a.eval τ).1 := hit.1
    have y : (Fixed.facing c back).2 =
        edgeHeight (l.a.eval τ) (l.b.eval τ) (a.eval τ).1 := by
      rw [←x]
      exact hit.2.trans (by unfold Fixed.facing lineYAt edgeHeight edgeSlope;ring)
    have old : (w.x.lane (!b)).map (Loc.eval τ) = UpperChain (oldInner w τ) := by
      rw [←w.post.model.other]
      exact (ctx.chains _).order
    have other : (w.x.lane b).map (Loc.eval τ) = UpperChain (oldOuter w τ) :=
      (ctx.cert.directions b).source.trans (pad.legal.side_canonical b)
    obtain ⟨r,mr,er⟩ := tip_of_vertex old edge.1
    obtain ⟨s,ms,es⟩ := tip_of_vertex old edge.2.1
    obtain ⟨v,mv,u,mu,lt,ey⟩ := tip_support other span (Fixed.front c back)
    rw [x] at ey
    apply sep r mr s ms v mv u mu (by rw [er,es];exact edge.2.2.1) lt
    rw [er,es]
    exact y.symm.trans ey

theorem support {d : Directory} {k : ℕ} (w : Work root I J K G u b flip p xs h f s out)
    (ready : StrongReady certified d root I K u k h) :
    Refresh.Keys w ∧ Refresh.Walls w ∧ GuardedArchive w.x I K := by
  obtain ⟨tags,guard⟩ := input w ready
  exact ⟨keys w,walls tags,guard⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
