module
public import DCH.Unified.Merger.ColumnRay.RoofResult
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

open Overlay

def testVerticalPaddedRoutine : Program := .seq (port 27)
  (Exact.pointLoad.toRoutine (port 27)) (Exact.vertical true)
def testEqualityVerticalRoutine := Exact.vertical false

variable {s : StoreCol} {v : Window} {w : Loc} {phi : ℕ} {o f : Rows}
  {τ : Params} {U S V : Finset Point} {H : Finset Shortcut}

theorem testVerticalPaddedRoutine_runs (base : Exact.Ready s v phi o f)
    (ptr : (low s).reg 28 = .ptr w.cache) (ca : Shadow.Cache f w)
    (h : Exact.Bracket τ v (w.eval τ))
    (edge : (⟨v.l.eval τ,v.r.eval τ⟩ : Overlay.Edge) ∈ edges (UpperChain U))
    (xs : ∀ a ∈ v.all, Exact.XSign true (Exact.point w) τ a)
    (sg : Exact.SideSign true (Exact.point w) τ v.l v.r) :
    ∃ t l r p y k, testVerticalPaddedRoutine.Runs s t k (splitPeak v f) ∧
      t.heap = l ∪ r ∪ f ∧ l.Disjoint r ∧ (l ∪ r).Disjoint f ∧ Exact.Pair t v l r p y ∧
      k + reserve v.left.length p + reserve v.right.length y ≤
        reserve v.all.length phi + Exact.roofFee true + 8 ∧ Exact.RoofResult t (w.eval τ) U := by
  obtain ⟨u,prep,input,_⟩ := Exact.pointLoad_runs base ptr ca h xs
  obtain ⟨t,l,r,p,y,k,go,hp,dl,df,pair,bill,out⟩ := Exact.vertical_runs input h rfl edge sg
  have le : s.size ≤ splitPeak v f := by
    obtain ⟨g,m,pad,_,core⟩ := base.tree.model
    obtain ⟨items,model,e,_⟩ := core.unpack
    have len : items.length = m.length := by simpa [entries,columns] using congrArg List.length e
    have := model.card_le
    rw [Store.size,base.heap,rows_union_card base.sep,splitPeak,pad.parts]
    simp only [List.length_append];omega
  exact ⟨_,_,_,_,_,_,(Routine.seq_runs (port 27) prep go).mono le_rfl (max_le le le_rfl),
    hp,dl,df,pair,by omega,out⟩

/-- Saved ports 6–9 are the caches of the two defining edges in order.
The only denominator condition concerns the evaluated lines. No raw
denominator, scalar approximation or locator at the crossing is used. -/
theorem testEqualityVerticalRoutine_runs {e : EdgeEquality S V H} {q : Exact.Query}
    (base : Exact.Ready s v phi o f) (args : q.loaded s) (ready : q.ready f)
    (left : q.a.eval τ = e.l) (right : q.b.eval τ = e.r)
    (onEdge : e.point ∈ segment ℝ (q.c.eval τ) (q.d.eval τ))
    (den : (Exact.meet q τ).2.2 ≠ 0) (h : Exact.Bracket τ v e.point)
    (edge : (⟨v.l.eval τ,v.r.eval τ⟩ : Overlay.Edge) ∈ edges (UpperChain U))
    (xs : ∀ a ∈ v.all, Exact.XSign false q τ a)
    (sg : Exact.SideSign false q τ v.l v.r) :
    ∃ t l r p y k, testEqualityVerticalRoutine.Runs s t k (splitPeak v f) ∧
      t.heap = l ∪ r ∪ f ∧ l.Disjoint r ∧ (l ∪ r).Disjoint f ∧ Exact.Pair t v l r p y ∧
      k + reserve v.left.length p + reserve v.right.length y ≤
        reserve v.all.length phi + Exact.roofFee false ∧ Exact.RoofResult t e.point U := by
  have geo := Exact.intersection (q:=q) (τ:=τ) (by rw [left,right];exact e.along) onEdge den
  exact Exact.vertical_runs ⟨base.tree,base.heap,base.sep,args,ready,base.loc,
    h.partition geo xs⟩ h geo edge sg

end DCH.Unified.Merger.ColumnRay
