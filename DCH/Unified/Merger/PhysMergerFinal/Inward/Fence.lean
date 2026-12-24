module
public import DCH.Unified.Merger.PhysMergerFinal.Inward.Travel
import Mathlib.Tactic

/-! Cache identities determine the terminal pair. The weak inequality on
the far vertex handles a terminal column coinciding with a vertex. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Inward
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay
open TieBookWrapper (Heap)
open TwoPhaseEngine TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open scoped Classical

variable {s t u : State} {f : Heap} {q p r : Exact.Query}
  {east pick more : Bool} {τ : Params}

open Set
variable {S T : Finset Point} {xs ys : List Loc} {x y z : ℝ} {g : Gate}
  {loc out : Point → Loc} {a b c d : Point}

theorem reflected (east : Bool) (z : ℝ) : axis east (axis east z) = z := by
  cases east <;> simp [axis]

theorem reflected_roof (east : Bool) (S : Finset Point) (z : ℝ) :
    roofAt east S (axis east z) = roof (UpperChain S) z := by rw [roofAt,reflected]

theorem Ends.unique (l : Ends east S y a b) (r : Ends east S y c d) : b = d := by
  obtain ⟨z,lt,gt⟩ := exists_between (max_lt l.2.1 r.2.1)
  have one : Through east S (axis east z) a b :=
    ⟨l.1,by rw [reflected];exact (max_lt_iff.mp lt).1,by rw [reflected];exact gt.trans_le l.2.2⟩
  have two : Through east S (axis east z) c d :=
    ⟨r.1,by rw [reflected];exact (max_lt_iff.mp lt).2,by rw [reflected];exact gt.trans_le r.2.2⟩
  have pair := Prod.mk.inj (event_edge_unique upperVertex_x_injective one.ordered.1 two.ordered.1
    .finite (x:=axis east z) one.ordered.2 two.ordered.2)
  cases east
  · exact pair.1
  exact pair.2

def Fenced (g : Gate) (east : Bool) (S T : Finset Point) (loc out : Point → Loc) (y : ℝ) :=
  g.flag = .nil → ∃ l r u v, Ends east S y l r ∧ Ends east T y u v ∧
    g.first = .ptr (loc r).cache ∧ g.second = .ptr (out v).cache

theorem Fenced.stop (fence : Fenced g east S T loc out y) (flag : g.flag = .nil)
    (l : Ends east S y a b) (r : Ends east T y c d) :
    g.stops ⟨loc a,loc b,out c,out d⟩ := by
  obtain ⟨_,_,_,_,one,two,left,right⟩ := fence flag
  obtain rfl := l.unique one
  obtain rfl := r.unique two
  exact ⟨flag,left,right⟩

private theorem same_col {v w : Loc} (left : TaggedPointRow f v.cache v.point)
    (right : TaggedPointRow f w.cache w.point) (eq : Word.ptr v.cache = .ptr w.cache) :
    col east τ v = col east τ w := by
  rw [←Word.ptr.inj eq] at right
  rw [col,col,Loc.eval,Loc.eval,DisjointCoreTwoPhase.Scan.cache_eq left right]

theorem Fenced.covers (fence : Fenced g east S T loc out y)
    (m : Lanes f east τ xs ys S T loc out) (le : axis east z ≤ axis east y) :
    Covers g east z τ xs ys := by
  intro v mv w mw flag one two
  obtain ⟨_,_,_,_,ab,cd,left,right⟩ := fence flag
  have b := ab.1.points.2.1
  have d := cd.1.points.2.1
  rw [same_col (m.top _ mv) (m.top _ (m.first.mem _ b)) (one.symm.trans left),
    same_col (m.bottom _ mw) (m.bottom _ (m.second.mem _ d)) (two.symm.trans right),
    col,col,m.first.eval _ b,m.second.eval _ d]
  exact ⟨le.trans ab.2.2,le.trans cd.2.2⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Inward
