module
public import DCH.Unified.Merger.ColumnRay.Probe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical

open PerturbCmp
variable {τ : Params} {s : Splitter.Mem} {w : Loc} {vs : List Loc}
  {x : Data} {sd : Bool} {o f : Rows} {phi : ℕ}

private theorem transition (ys : List Loc) (u : Loc) (le : (u.eval τ).1 ≤ (w.eval τ).1)
    (above : ∃ y ∈ ys, (w.eval τ).1 < (y.eval τ).1) :
    ∃ v : Window, v.all = u :: ys ∧ (v.l.eval τ).1 ≤ (w.eval τ).1 ∧
      (w.eval τ).1 < (v.r.eval τ).1 := by
  induction ys generalizing u with
  | nil => simp at above
  | cons y ys ih =>
    by_cases gt : (w.eval τ).1 < (y.eval τ).1
    · exact ⟨⟨[],u,y,ys⟩,rfl,le,gt⟩
    obtain ⟨v,eq,l,r⟩ := ih y (le_of_not_gt gt) (by
      obtain ⟨z,m,h⟩ := above
      exact ⟨z,(List.mem_cons.mp m).resolve_left (by rintro rfl;contradiction),h⟩)
    exact ⟨{v with before := u :: v.before},congrArg (u :: ·) eq,l,r⟩

/-- The bracket and raw predecessor locator are witnesses, never input registers. -/
theorem covered_input {lo hi : ℝ}
    (live : Direct.Live x f sd) (sub : vs ⊆ x.lane sd)
    (tree : ColumnTree (s.reg 0) (s.reg 24) (s.reg 25) vs phi o)
    (heap : s.heap = o ∪ f) (dis : o.Disjoint f) (ptr : s.reg 28 = .ptr w.cache)
    (cache : Shadow.Cache f w)
    (ord : vs.Pairwise (fun a b => (a.eval τ).1 < (b.eval τ).1))
    (span : (∃ u ∈ vs, (u.eval τ).1 ≤ lo) ∧ (∃ u ∈ vs, hi ≤ (u.eval τ).1))
    (mid : (w.eval τ).1 ∈ Set.Ioo lo hi)
    (raw : ∀ u ∈ vs, ((u.eval τ).1 ≤ (w.eval τ).1 → key u ≤ key w) ∧
      ((w.eval τ).1 < (u.eval τ).1 → key w ≤ key u))
    (sign : ∀ u ∈ vs, Perturb.HasSign (decidePred polyCmpX ![u.point,w.point])
      ((u.eval τ).1 - (w.eval τ).1)) :
    ∃ v, v.all = vs ∧ Input s v w phi o f ∧ Brackets τ v w := by
  obtain ⟨⟨u,mu,low⟩,y,my,high⟩ := span
  cases vs with
  | nil => contradiction
  | cons a ys =>
    have le : (a.eval τ).1 ≤ (w.eval τ).1 := by
      have q := low.trans mid.1.le
      rcases List.mem_cons.mp mu with rfl|m
      · exact q
      exact le_trans (le_of_lt ((List.pairwise_cons.mp ord).1 u m)) q
    have gt := mid.2.trans_le high
    obtain ⟨v,eq,l,r⟩ := transition ys a le
      ⟨y,(List.mem_cons.mp my).resolve_left (by rintro rfl;exact gt.not_ge le),gt⟩
    have ml : v.l ∈ a::ys := by rw [←eq];simp [Window.all,Window.left]
    have mr : v.r ∈ a::ys := by rw [←eq];simp [Window.all,Window.right]
    have mc : v.candidate w ∈ a::ys := by unfold Window.candidate;split <;> assumption
    have m := sub mc
    obtain ⟨_,_,e⟩ := List.append_of_mem m
    obtain ⟨row,lk,_,pay,_⟩ := live.row e
    exact ⟨v,eq,⟨by rwa [eq],heap,dis,ptr,cache,⟨row,lk,pay⟩,live.cache _ m⟩,
      l,r,(raw _ ml).1 l,(raw _ mr).2 r,sign _ mc⟩

end DCH.Unified.Merger.ColumnRay
