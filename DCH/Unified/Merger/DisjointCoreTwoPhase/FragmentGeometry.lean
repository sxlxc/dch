module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FragmentStack
public import DCH.Merger.StablePartner
public import DCH.Merger.ExteriorCuts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open PerturbCmp Cleanup Fusion
open scoped Classical

variable {s t : State} {c : Contact} {v : Loc} {i j k n : ℕ} {b : Bool}
    {τ : Params} {S T : Finset Point} {H D : Finset Shortcut}
    {e : EdgeEquality S T H} {f : EdgeEquality T S D}

private theorem common_edge {a d p q : Point} (x : Adjacent (upperVertices S) a d)
    (y : Adjacent (upperVertices S) p q) (same : a = p ∨ d = q) : a = p ∧ d = q := by
  rcases same with rfl|rfl
  · exact ⟨rfl,upperVertex_x_injective x.2.1 y.2.1
      (le_antisymm (x.2.2.2 q y.2.1 y.2.2.1) (y.2.2.2 d x.2.1 x.2.2.1))⟩
  refine ⟨upperVertex_x_injective x.1 y.1 (le_antisymm ?_ ?_),rfl⟩
  · exact le_of_not_gt fun h => x.2.2.1.not_ge (y.2.2.2 a x.1 h)
  exact le_of_not_gt fun h => y.2.2.1.not_ge (x.2.2.2 p y.1 h)

/-- The opposite descriptor faces the source edge, with the polarity of
the endpoint reversed. The two certificates describe the same point. -/
theorem Geometry.reverse_matches (a : Geometry c b τ e) (eq : e.point = f.point)
    (edge : Adjacent (upperVertices S) ((mirror c b v i).a.eval τ) ((mirror c b v i).b.eval τ)) :
    (reverseEnd c b v i j).matches τ (!b) (.equality f) := by
  have span := Exterior.segment_column a.edge.2.2.1.le a.meet
  rw [eq] at span
  have strict : EventTag.finite.InSpan (c.a.eval τ) (c.b.eval τ) f.point.1 :=
    ⟨lt_of_le_of_ne span.1 (f.no_vertex a.edge.1),
      lt_of_le_of_ne span.2 (f.no_vertex a.edge.2.1).symm⟩
  obtain ⟨l,r⟩ := Prod.mk.inj (event_edge_unique upperVertex_x_injective a.edge f.edge
    .finite (x:=f.point.1) strict f.column)
  have shared : (mirror c b v i).a.eval τ = e.l ∨ (mirror c b v i).b.eval τ = e.r := by
    cases b
    · exact .inr a.vertex
    exact .inl a.vertex
  obtain ⟨left,right⟩ := common_edge edge e.edge shared
  refine ⟨rfl,?_,mirror c b v i,rfl,edge,?_⟩
  · cases b
    · exact l
    exact r
  rw [left,right,← eq]
  exact e.along

theorem Fragment.descriptor_rows (a : Fragment s t b c v i j k n) :
    t.heap.lookup j = some (boundRow (reverseEnd c b v i j)) ∧
      t.heap.lookup i = some (lineRow (mirror c b v i)) := by
  have inc : Seed.Contains (endRows s.heap c b v i j) t.heap := by
    rw [a.heap]
    exact fun _ _ lk => Divide.include_insert a.header _ _ _ (Divide.include_insert a.cut _ _ _ lk)
  exact ⟨inc _ _ (Finmap.lookup_insert _),inc _ _ (Divide.include_insert a.bound _ _ _
    (Finmap.lookup_insert _))⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
