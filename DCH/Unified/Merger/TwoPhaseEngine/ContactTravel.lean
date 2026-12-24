module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactRoad
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open Set
variable {S : Finset Point} {xs : List Loc} {a b : Point} {loc : Point → Loc} {x y : ℝ}

def between (e : Bool) (S : Finset Point) (x y : ℝ) :=
  (vertexFinset S).filter fun z => axis e x < axis e z.1 ∧ axis e z.1 < axis e y

theorem fewer (mem : b ∈ upperVertices S) (xb : axis east x < axis east b.1)
    (by_ : axis east b.1 < axis east y) :
    (between east S b.1 y).card < (between east S x y).card := by
  apply Finset.card_lt_card
  constructor
  · intro z mz
    obtain ⟨m,l,r⟩ := Finset.mem_filter.mp mz
    exact Finset.mem_filter.mpr ⟨m,xb.trans l,r⟩
  intro back
  have m := back (show b ∈ between east S x y from
    Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr mem,xb,by_⟩)
  exact lt_irrefl _ (Finset.mem_filter.mp m).2.1

def Through (e : Bool) (S : Finset Point) (y : ℝ) (l r : Point) :=
  Arc e S l r ∧ axis e l.1 < axis e y ∧ axis e y < axis e r.1

theorem Road.travel (path : Road pick f east τ xs S loc) (edge : Arc east S a b)
    (span : InnerSpan (UpperChain S) y) (miss : ∀ u ∈ upperVertices S, u.1 ≠ y)
    (ax : axis east a.1 ≤ axis east x) (xb : axis east x < axis east b.1)
    (xy : axis east x < axis east y) :
    ∃ l r n, n ≤ (between east S x y).card ∧ Through east S y l r ∧
      Trail pick f east τ xs (roofAt east S) (axis east y) (loc l) (loc r) (loc a) (loc b) n := by
  generalize len : (between east S x y).card = size
  induction size using Nat.strong_induction_on generalizing x a b with
  | h k ih =>
    subst k
    obtain ⟨ma,mb,_⟩ := edge.points
    by_cases lt : axis east b.1 < axis east y
    · obtain ⟨c,hc⟩ := next_arc mb lt span
      have drop := fewer mb xb lt
      obtain ⟨l,r,n,small,hit,tail⟩ := ih _ drop hc le_rfl hc.points.2.2 lt rfl
      refine ⟨l,r,n+1,by omega,hit,.step (path.segment edge) ?_ (path.step _ _ hc) tail⟩
      rwa [col,path.eval _ mb]
    have ne : axis east b.1 ≠ axis east y := by
      cases east <;> simpa [axis] using miss b mb
    have gt := lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm ne)
    refine ⟨a,b,0,Nat.zero_le _,⟨edge,ax.trans_lt xy,gt⟩,.last (path.segment edge) ?_⟩
    rw [col,col,path.eval _ ma,path.eval _ mb]
    exact ⟨ax.trans_lt xy,gt⟩

theorem inner {T : Finset Point} {H : Finset Shortcut} (e : EdgeEquality S T H) :
    InnerSpan (UpperChain S) e.point.1 :=
  ⟨⟨_,mem_upperChain.mpr e.edge.1,e.column.1⟩,_,mem_upperChain.mpr e.edge.2.1,e.column.2⟩

end DCH.Unified.Merger.TwoPhaseEngine.Contact
