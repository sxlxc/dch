module

public import DCH.IntervalTree.Materialize
public import DCH.IntervalTree.PublicQuery
import Mathlib.Tactic

/-! The query budget on a materialized B-tree distinguishes visits to
secondary structures from routing comparisons. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree

theorem Page.route_budget {β ν : Type*} (p : Page ℝ β) (child : β → Route ν)
    (bucket : ν → Finset Point) (K n : ℕ)
    (sub : ∀ b ∈ p.entries, ((child b).layout.materialize bucket).queryBudget K ≤ n) :
    ((p.route child).layout.materialize bucket).queryBudget K ≤ p.height + n := by
  induction p with
  | tip b => simpa [route,height] using sub b (by simp [entries])
  | fork k l r il ir =>
    have hl := il (fun b hb => sub b (List.mem_append_left _ hb))
    have hr := ir (fun b hb => sub b (List.mem_append_right _ hb))
    simp only [route,Route.layout,Layout.materialize,Index.queryBudget,height]; omega

def levelCost (g K : ℕ) := Nat.clog 2 (2*g) + K + 1

private theorem children_budget {g h} (hg : 2 ≤ g) (cs : List (Tree ℝ g h)) (ne : cs ≠ [])
    (limit : cs.length ≤ 2*g) (bucket : NodeName → Finset Point) (K : ℕ)
    (sub : ∀ t ∈ cs, ((subtreeRoute hg t).layout.materialize bucket).queryBudget K ≤ (h+1)*levelCost g K+1) :
    (((buildPage cs ne).route (subtreeRoute hg)).layout.materialize bucket).queryBudget K ≤
      Nat.clog 2 (2*g)+(h+1)*levelCost g K+1 := by
  have cap := (Page.build_height (Page.midpoint (low (g := g) (h := h)) high) (cs.head ne) (Nat.clog 2 cs.length) cs).trans
    (Nat.clog_mono_right 2 limit)
  have charged := Page.route_budget (buildPage cs ne) (subtreeRoute hg) bucket K _ (by rw [page_entries]; exact sub)
  change (buildPage cs ne).height ≤ _ at cap
  omega

theorem subtree_budget {g} (hg : 2 ≤ g) (bucket : NodeName → Finset Point) (K : ℕ) {h} (t : Tree ℝ g h) :
    ((subtreeRoute hg t).layout.materialize bucket).queryBudget K ≤ (h+1)*levelCost g K+1 := by
  induction h with
  | zero => change K+1+1 ≤ 1*levelCost g K+1; unfold levelCost; omega
  | succ h ih =>
    have kids := children_budget hg t.val (List.ne_nil_of_length_pos (by have := t.property.1; omega))
      t.property.2 bucket K (fun c _ => ih c)
    change K+1+_ ≤ ((h+1)+1)*levelCost g K+1
    rw [Nat.add_mul,Nat.one_mul]; unfold levelCost at *; omega

theorem Root.query_budget {g} (hg : 2 ≤ g) (t : Root ℝ g) (bucket : NodeName → Finset Point) (K : ℕ) :
    ((t.layout hg).materialize bucket).queryBudget K ≤ (t.height+1)*levelCost g K+1 := by
  cases t with
  | empty => change K+1+1 ≤ 1*levelCost g K+1; unfold levelCost; omega
  | one => change K+1+1 ≤ 1*levelCost g K+1; unfold levelCost; omega
  | node cs deg =>
    rename_i h
    have kids := children_budget hg cs (List.ne_nil_of_length_pos (by omega)) deg.2 bucket K
      (fun c _ => subtree_budget hg bucket K c)
    change K+1+_ ≤ ((h+1)+1)*levelCost g K+1
    rw [Nat.add_mul,Nat.one_mul]; unfold levelCost at *; omega

theorem Root.height_bound {α : Type*} {g} (hg : 2 ≤ g) (t : Root α g) :
    t.height ≤ Nat.log g t.keys.length + 1 := by
  cases t with
  | empty | one => exact Nat.zero_le _
  | node cs deg =>
    rename_i h
    have : cs ≠ [] := List.ne_nil_of_length_pos (by omega)
    let child := cs.head this
    have member : child ∈ cs := List.head_mem this
    have part := (List.singleton_sublist.mpr member).flatMap leaves
    have size : g^h ≤ (cs.flatMap leaves).length := (weight child).trans (by simpa using part.length_le)
    have pos : 0 < (cs.flatMap leaves).length := (pow_pos (by omega : 0 < g) h).trans_le size
    exact Nat.add_le_add_right ((Nat.le_log_iff_pow_le (by omega) pos.ne').mpr size) 1

end DCH.IntervalTree.BTree
