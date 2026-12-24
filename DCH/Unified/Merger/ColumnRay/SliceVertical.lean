module
public import DCH.Unified.Merger.ColumnRay.PaddedCoverage
public import DCH.Unified.Merger.ColumnRay.Interior
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

open Overlay Filter
variable {s : StoreCol} {vs pre post : List Loc} {o f : Rows} {phi : ℕ}
  {x : Data} {sd : Bool} {S V : Finset Point} {H : Finset Shortcut}

/-- Query a whole slice using the two endpoints of the old inner edge
and the line recorded by the matching boundary. The bracket is an output
witness. A single eventual statement covers every edge in the slice. -/
theorem testEqualityVertical_onSlice {a b : Loc} {line : Line} {rec_ : BoundRec} {back : Bool}
    (bound : rec_.line = some line)
    (live : Direct.Live x f sd) (cut : x.lane sd = pre ++ vs ++ post)
    (tree : Padded s vs phi o) (heap : s.heap = o ∪ f) (sep : o.Disjoint f)
    (args : (Exact.Query.mk a b line.a line.b).loaded s)
    (ready : (Exact.Query.mk a b line.a line.b).ready f) :
    ∀ᶠ τ in levels, ∀ (U : Finset Point) (e : EdgeEquality S V H),
      rec_.matches τ back (.equality e) → a.eval τ = e.l → b.eval τ = e.r →
      (Exact.meet ⟨a,b,line.a,line.b⟩ τ).2.2 ≠ 0 →
      (x.lane sd).map (Loc.eval τ) = UpperChain U → Exact.Spans vs τ e.point →
      ∃ (v : Window), ∃ t l r p y k, v.all = vs ∧ Exact.Bracket τ v e.point ∧
        testEqualityVerticalRoutine.Runs s t k (splitPeak v f) ∧
        t.heap = l ∪ r ∪ f ∧ l.Disjoint r ∧ (l ∪ r).Disjoint f ∧ Exact.Pair t v l r p y ∧
        k + reserve v.left.length p + reserve v.right.length y ≤
          reserve vs.length phi + Exact.roofFee false ∧ Exact.RoofResult t e.point U := by
  filter_upwards [Exact.slice_signs false ⟨a,b,line.a,line.b⟩ vs] with τ signs
  intro U e matched left right den chain span
  obtain ⟨_,_,l,hl,_,onEdge⟩ := matched
  have eq : line = l := Option.some.inj (bound.symm.trans hl)
  subst l
  obtain ⟨v,eq,base,h,edge⟩ := Exact.covered live cut chain tree heap sep span
  rw [←eq] at signs
  obtain ⟨t,l,r,p,y,k,run,hp,dl,df,pair,bill,out⟩ :=
    testEqualityVerticalRoutine_runs base args ready left right onEdge den h edge signs.1
      (signs.2 _ (by simp [Window.all,Window.left]) _ (by simp [Window.all,Window.right]))
  exact ⟨_,_,_,_,_,_,_,eq,h,run,hp,dl,df,pair,by rwa [←eq],out⟩

theorem testVerticalPadded_onSlice {w : Loc} (live : Direct.Live x f sd)
    (cut : x.lane sd = pre ++ vs ++ post)
    (tree : Padded s vs phi o) (heap : s.heap = o ∪ f) (sep : o.Disjoint f)
    (ptr : (low s).reg 28 = .ptr w.cache) (ca : Shadow.Cache f w) :
    ∀ᶠ τ in levels, ∀ U : Finset Point, (x.lane sd).map (Loc.eval τ) = UpperChain U →
      Exact.Spans vs τ (w.eval τ) →
      ∃ (v : Window), ∃ t l r p y k, v.all = vs ∧ Exact.Bracket τ v (w.eval τ) ∧
        testVerticalPaddedRoutine.Runs s t k (splitPeak v f) ∧
        t.heap = l ∪ r ∪ f ∧ l.Disjoint r ∧ (l ∪ r).Disjoint f ∧ Exact.Pair t v l r p y ∧
        k + reserve v.left.length p + reserve v.right.length y ≤
          reserve vs.length phi + Exact.roofFee true + 8 ∧ Exact.RoofResult t (w.eval τ) U := by
  filter_upwards [Exact.slice_signs true (Exact.point w) vs] with τ signs
  intro U chain span
  obtain ⟨v,eq,base,h,edge⟩ := Exact.covered live cut chain tree heap sep span
  rw [←eq] at signs
  obtain ⟨t,l,r,p,y,k,run,hp,dl,df,pair,bill,out⟩ :=
    testVerticalPaddedRoutine_runs base ptr ca h edge signs.1
      (signs.2 _ (by simp [Window.all,Window.left]) _ (by simp [Window.all,Window.right]))
  exact ⟨_,_,_,_,_,_,_,eq,h,run,hp,dl,df,pair,by rwa [←eq],out⟩

end DCH.Unified.Merger.ColumnRay
