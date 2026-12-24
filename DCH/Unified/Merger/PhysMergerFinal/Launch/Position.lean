module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Route
import Mathlib.Tactic

/-! A physically inverted endpoint always admits the directed walk. Uniqueness of the execution fixes the output before the perturbation is chosen. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Launch
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}


def Located (w : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (z : SiteData) (back : Bool) (s : State) :=
  ∀ inside outside, Route w τ inside outside → ∀ e : End w τ,
    (if back then z.hi else z.lo).matches τ back e → ∀ y,
    (InnerSpan (UpperChain (oldInner w τ)) y ∧ InnerSpan (UpperChain (edited w τ)) y) →
    axis (!back) e.point.1 < axis (!back) y → AtStart w τ back e.point.1 inside outside s

def price (wall : Bool) := time wall 0

theorem linear (wall : Bool) (n : ℕ) : time wall n ≤ price wall * (1+n) := by
  unfold price time cost Zone.patchWalkFee
  rw [Nat.mul_one]
  nlinarith

theorem unique_output {m : Machine} {a c d : State} {k j n p}
    (first : m.Runs a c k j) (second : m.Runs a d n p) : c = d := by
  obtain ⟨x,eq,one,_⟩ := first.call
  obtain ⟨y,other,two,_⟩ := second.call
  exact eq.symm.trans ((congrArg m.memory (one.unique two).1).trans other)

theorem position_runs {frame : Heap} (mem : z ∈ stream false w.hist)
    (flag : w.Decides z back .nil) (load : Zone.Loaded s frame q w.lo w.hi)
    (sub : Contains frame s.heap) (inc : Contains w.ext frame)
    (query : w.Agrees z back wall q)
    (station : ∀ᶠ τ in levels, ∀ e : End w τ, (if back then z.hi else z.lo).matches τ back e →
      Station (w.data.lane (!b)) τ wall q e) :
    ∃ v, (enter back wall).Runs s v (price wall * (1+xs.length)) s.size ∧
      v.heap = s.heap ∧ ∀ᶠ τ in levels, Located w τ z back v := by
  have all : ∀ᶠ τ in levels, ∀ inside outside, Route w τ inside outside → ∀ e : End w τ,
      (if back then z.hi else z.lo).matches τ back e → ∀ y,
      (InnerSpan (UpperChain (oldInner w τ)) y ∧ InnerSpan (UpperChain (edited w τ)) y) →
      axis (!back) e.point.1 < axis (!back) y →
      ∃ v, (enter back wall).Runs s v (time wall xs.length) s.size ∧
        v.heap = s.heap ∧ AtStart w τ back e.point.1 inside outside v := by
    filter_upwards [w.ordered,flag,query,station,Exact.slice_signs wall q (w.lo :: (w.vs ++ [w.hi]))]
      with τ data bit agree st sg
    obtain ⟨a,_⟩ := data
    intro i j path e hit y span width
    exact enter_runs a.toSlab path e (((bit.2 _ hit).1).mp rfl) (st e hit)
      load sub inc (agree _ hit) sg.1 span width
  obtain ⟨τ,go,⟨i,j,path⟩,a,_,_,_,_,_,order,_⟩ := (all.and ((routes w).and w.ordered)).exists
  obtain ⟨l,r,lo,ord,hi,low,high,_⟩ := order.stationary_band mem
  have start : ∃ v, (enter back wall).Runs s v (time wall xs.length) s.size ∧ v.heap = s.heap := by
    have range : ∃ e : End w τ, (if back then z.hi else z.lo).matches τ back e ∧
        ∃ y, y ∈ Set.Icc a.w.faces.p.point.1 a.w.faces.q.point.1 ∧
          axis (!back) e.point.1 < axis (!back) y := by
      cases back
      · exact ⟨l,low,r.point.1,⟨lo.trans ord.1.le,hi⟩,ord.1⟩
      exact ⟨r,high,l.point.1,⟨lo,ord.1.le.trans hi⟩,neg_lt_neg ord.1⟩
    obtain ⟨e,hit,y,yok,width⟩ := range
    obtain ⟨v,run,hp,_⟩ := go i j path e hit y (a.fr.domain _ yok) width
    exact ⟨v,run,hp⟩
  obtain ⟨v,run,hp⟩ := start
  refine ⟨v,run.mono (linear ..) le_rfl,hp,?_⟩
  filter_upwards [all] with σ next
  intro i j path e hit y span width
  obtain ⟨v',call,_,correct⟩ := next i j path e hit y span width
  rw [unique_output run call];exact correct

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
