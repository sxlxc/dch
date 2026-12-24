module
public import DCH.Unified.Merger.TwoPhaseEngine.RefineStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open DCH.Merger OracleArray Overlay
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase PerturbCmp
open TieBookWrapper (Heap)
open scoped Classical

variable {S T U : Finset Point} {H : Finset Shortcut} {a d : SiteEnd S T H}
  {u : PayloadState S} {query : PayloadQuery u a d} {s t : State} {g : Heap}
  {z : SiteData} {i : ℕ} {l r : ColumnRay.Shot} {τ : Params}

/-- One unit for the final pause, plus two for each possible split. -/
def probeBudget (S : Finset Point) (a b : ℝ) := 2*(pendingVertices S a b).card+1

theorem budget_children {v : Point} {x y l r : ℝ}
    (vertex : v ∈ upperVertices S) (pos : v.1 ∈ Set.Ioo x y)
    (left : l ≤ v.1) (right : v.1 ≤ r) :
    1 + probeBudget S x l + probeBudget S r y ≤ probeBudget S x y := by
  let A := pendingVertices S x l
  let B := pendingVertices S r y
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p m n
    exact (Finset.mem_filter.mp m).2.2.not_ge
      ((left.trans right).trans (Finset.mem_filter.mp n).2.1.le)
  have missing : v ∉ A ∪ B := by
    intro hit
    rcases Finset.mem_union.mp hit with m|m
    · exact (Finset.mem_filter.mp m).2.2.not_ge left
    exact (Finset.mem_filter.mp m).2.1.not_ge right
  have sub : insert v (A ∪ B) ⊆ pendingVertices S x y := by
    intro p m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr vertex,pos⟩
    rcases Finset.mem_union.mp m with m|m
    · obtain ⟨v,hl,hr⟩ := Finset.mem_filter.mp m
      exact Finset.mem_filter.mpr ⟨v,hl,hr.trans (left.trans_lt pos.2)⟩
    obtain ⟨v,hl,hr⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨v,(pos.1.trans_le right).trans hl,hr⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_insert_of_notMem missing,Finset.card_union_of_disjoint dis] at le
  unfold A B at le
  unfold probeBudget
  omega

/-- Physical children overlap at the pivot. Counting strict interior
vertices makes the sum decrease even if one slice retains its full size.
The same bound applies after trimming to the two contacts of an inversion. -/
theorem Branch.descent (out : Branch z s t g (i+1) l r)
    (free : query.colors.Uncolored (i+1)) (rows : SliceRows a.point d.point u.rows)
    (points : z.inner.map (Loc.eval τ) = u.rows.items.map SiteInput.p) :
    ∃ hi : i < u.rows.size, ∃ hj : i < z.inner.length,
      let v := u.rows.get i hi
      (l.bound true).vertex.cache = z.inner[i].cache ∧ z.inner[i].eval τ = v.p ∧
      ∀ x y : ℝ, x ≤ v.p.1 → v.p.1 ≤ y →
        1 + probeBudget S a.point.1 x + probeBudget S y d.point.1 ≤
          probeBudget S a.point.1 d.point.1 := by
  obtain ⟨hi,hj,cache,eq,pos,_⟩ := out.geometry free rows points
  exact ⟨hi,hj,cache,eq,fun _ _ => budget_children (u.rows.get i hi).ray.vertex pos⟩

/-- Charge the actual probe and both children's remaining probe budgets
against the parent. No agreement with an array search is used. -/
theorem Branch.charge {k : ℕ} (out : Branch z s t g (i+1) l r)
    (free : query.colors.Uncolored (i+1)) (rows : SliceRows a.point d.point u.rows)
    (points : z.inner.map (Loc.eval τ) = u.rows.items.map SiteInput.p)
    (bill : k + archiveReserve [l.site,r.site] ≤ siteReserve z + probeFee + 129) :
    ∃ hi : i < u.rows.size, let v := u.rows.get i hi
      ∀ x y : ℝ, x ≤ v.p.1 → v.p.1 ≤ y →
        k + siteReserve l.site + siteReserve r.site +
          (probeFee+129)*(probeBudget S a.point.1 x + probeBudget S y d.point.1) ≤
          siteReserve z + (probeFee+129)*probeBudget S a.point.1 d.point.1 := by
  obtain ⟨hi,_,_,_,dec⟩ := out.descent free rows points
  refine ⟨hi,fun x y lx ry => ?_⟩
  have paid := Nat.mul_le_mul_left (probeFee+129) (dec x y lx ry)
  rw [Nat.add_assoc 1,Nat.mul_add,Nat.mul_one] at paid
  simp only [archiveReserve,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at bill
  omega

end DCH.Unified.Merger.TwoPhaseEngine.Refine
