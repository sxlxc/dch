module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Entries
public import DCH.Unified.Merger.TwoPhaseEngine.ContactResult
import Mathlib.Tactic

/-! A directed crossing determines whether a stationary splitter needs a cut.
The old boundary stores the first stationary vertex on or after its column.
The far endpoint of the new edge coincides with it exactly when the near
endpoint of this edge lies outside the old splitter. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open ColumnRay PerturbCmp Overlay TwoPhaseEngine TwoPhaseEngine.Contact
open scoped Classical

variable {S T V U : Finset Point} {H G : Finset Shortcut} {τ : Params}
  {x y c : ℝ} {east : Bool} {z : SiteData} {b : BoundRec} {v a r : Loc}
  {vs xs ys pre post : List Loc} {s : State} {f : Heap} {q : Exact.Query}
  {i : SiteEnd S V G} {e : EdgeEquality S T H}

def band (east : Bool) (S : Finset Point) (x y : ℝ) :=
  if east then closedPart (UpperChain S) x y else closedPart (UpperChain S) y x

theorem mem_band {p : Point} :
    p ∈ band east S x y ↔ p ∈ upperVertices S ∧
      axis east x ≤ axis east p.1 ∧ axis east p.1 ≤ axis east y := by
  cases east <;> simp [band,closedPart,axis,mem_upperChain,and_comm]

theorem ordered_band :
    (band east S x y).Pairwise (fun p q => p.1 < q.1) := by
  cases east <;> exact (upperChain_increasing S).filter _

def FirstVertex (east : Bool) (S : Finset Point) (x : ℝ) (p : Point) :=
  p ∈ upperVertices S ∧ axis east x ≤ axis east p.1 ∧
    ∀ w ∈ upperVertices S, axis east x ≤ axis east w.1 → axis east p.1 ≤ axis east w.1

theorem no_gap {a b p : Point} (edge : Arc east S a b) (m : p ∈ upperVertices S)
    (lt : axis east a.1 < axis east p.1) : axis east b.1 ≤ axis east p.1 := by
  cases east
  · change Adjacent _ b a at edge
    change -a.1 < -p.1 at lt
    exact neg_le_neg (le_of_not_gt fun h => (neg_lt_neg_iff.mp lt).not_ge
      (edge.2.2.2 _ m h))
  exact edge.2.2.2 _ m lt

theorem first_after {a b : Point} (edge : Through east S x a b) :
    FirstVertex east S x b :=
  ⟨edge.1.points.2.1,edge.2.2.le,fun _ m h => no_gap edge.1 m (edge.2.1.trans_le h)⟩

theorem old_vertex (m : b.matches τ (!east) i) :
    FirstVertex east S i.point.1 (b.vertex.eval τ) := by
  cases i with
  | selected p =>
    rw [m.2.1]
    exact ⟨p.rays.vertex,le_rfl,fun _ _ h => h⟩
  | equality g =>
    rw [m.2.1]
    cases east
    · exact first_after (a:=g.r) ⟨g.edge,neg_lt_neg g.column.2,neg_lt_neg g.column.1⟩
    exact first_after (a:=g.l) ⟨g.edge,g.column⟩

theorem directed_edge (res : Contact.Result f east τ xs ys U e s q) :
    (directed east q).a ∈ xs ∧ (directed east q).b ∈ xs ∧
    Through east S e.point.1 ((directed east q).a.eval τ) ((directed east q).b.eval τ) := by
  cases east
  · refine ⟨res.first.2,res.first.1,?_⟩
    change Through false S _ (q.b.eval τ) (q.a.eval τ)
    rw [res.left,res.right]
    exact ⟨e.edge,neg_lt_neg e.column.2,neg_lt_neg e.column.1⟩
  refine ⟨res.first.1,res.first.2,?_⟩
  change Through true S _ (q.a.eval τ) (q.b.eval τ)
  rw [res.left,res.right]
  exact ⟨e.edge,e.column⟩

theorem same_cache (chain : xs.map (Loc.eval τ) = UpperChain S)
    (unique : (xs.map Loc.cache).Nodup) (mv : v ∈ xs) (mr : r ∈ xs)
    (first : FirstVertex east S x (v.eval τ))
    (edge : Through east S c (a.eval τ) (r.eval τ))
    (lt : axis east x < axis east c) :
    r.cache = v.cache ↔ col east τ a < axis east x := by
  constructor
  · intro same
    have eq := List.inj_on_of_nodup_map unique mr mv same
    subst r
    exact lt_of_not_ge fun bad => edge.1.points.2.2.not_ge
      (first.2.2 _ edge.1.points.1 bad)
  intro h
  have le := no_gap edge.1 first.1 (lt_of_lt_of_le h first.2.1)
  have ge := first.2.2 _ edge.1.points.2.1 (lt.trans edge.2.2).le
  have eq := le.antisymm ge
  have nd : (xs.map (fun w => (w.eval τ).1)).Nodup := by
    rw [←Function.comp_def (f:=Prod.fst) (g:=Loc.eval τ),←List.map_map,chain]
    exact List.pairwise_map.mpr ((upperChain_increasing _).imp fun a => a.ne)
  exact congrArg Loc.cache (List.inj_on_of_nodup_map nd mr mv (by
    cases east <;> simpa [axis] using eq))

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim
