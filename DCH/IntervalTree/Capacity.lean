module

public import DCH.IntervalTree.ChunkCount
public import DCH.IntervalTree.OrderedInsert
import Mathlib.Tactic

/-! Local node population and finite-endpoint budget for Section 3.6.
Positive-width canonical chunks have a routing-key witness. At low
heights one may instead charge distinct finite endpoints of the subtree,
allowing the two chunks incident to a common boundary. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Finset
open BTree

theorem subtree_capacity {α : Type*} {g h} (t : Tree α g h) : (leaves t).length ≤ (2*g)^h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [leaves,List.length_flatMap]
    have sum := List.sum_le_sum (l := t.val) (f := fun c => (leaves c).length)
      (g := fun _ => (2*g)^h) (fun c _ => ih c)
    simp only [List.map_const',List.sum_replicate_nat] at sum
    rw [pow_succ,Nat.mul_comm ((2*g)^h)]
    exact sum.trans (Nat.mul_le_mul_right _ t.property.2)

theorem bounded_fibers {α β : Type*} [DecidableEq β] (objects : Finset α) (key : α → β) (keys : Finset β)
    (within : ∀ a ∈ objects, key a ∈ keys) (cap : ℕ)
    (small : ∀ k ∈ keys, (objects.filter (fun a => key a = k)).card ≤ cap) :
    objects.card ≤ keys.card*cap := by
  classical
  calc
    objects.card = ∑ k ∈ keys, (objects.filter (fun a => key a = k)).card :=
      (Finset.sum_card_fiberwise_eq_card_filter ..).trans (by simp [Finset.filter_eq_self.mpr within]) |>.symm
    _ ≤ ∑ _k ∈ keys, cap := Finset.sum_le_sum small
    _ = _ := by simp

theorem BTree.Page.keys_lt {β ν : Type*} (p : Page ℝ β) (id : β → ν) (under : β → Layout ν) :
    (p.route (fun t => Route.child (id t) (under t))).keys.card < p.entries.length := by
  classical
  induction p with
  | tip => simp [route,Route.keys,entries]
  | fork k l r il ir =>
    simp only [route,Route.keys,entries,List.length_append]
    have union := card_union_le (l.route (fun t => Route.child (id t) (under t))).keys
      (r.route (fun t => Route.child (id t) (under t))).keys
    have insert := Finset.card_insert_le k ((l.route (fun t => Route.child (id t) (under t))).keys ∪
      (r.route (fun t => Route.child (id t) (under t))).keys)
    omega

theorem split_leaf_count {g} (hg : 2 ≤ g) (xs : List ℝ) :
    (runKeys hg xs).1.keys.length ≤ xs.length := by
  induction xs with
  | nil => exact le_refl _
  | cons x xs ih =>
    have bound := (insertKey_step hg (runKeys hg xs).1 x).key_count
    exact bound.2.trans (Nat.add_le_add_right ih 1)

end DCH.IntervalTree
