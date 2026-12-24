module

public import DCH.IntervalTree.PageOrder
import Mathlib.Tactic

/-! Real-key endpoint B-trees with a balanced routing page at every
internal node. A node's mathematical name is its height and first key.
The proof concerns the represented layout; these names are not physical
pointers and rebuilding this value is not an update-cost implementation. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree
open Set

abbrev NodeName := ℕ × ℝ

def low {g h} (t : Tree ℝ g h) := (leaves t).headD 0
def high {g h} (t : Tree ℝ g h) := (leaves t).getLastD 0

theorem leaves_ne {g h} (hg : 2 ≤ g) (t : Tree ℝ g h) : leaves t ≠ [] :=
  List.ne_nil_of_length_pos ((pow_pos (by omega : 0 < g) h).trans_le (weight t))

theorem ends_mem {g h} (hg : 2 ≤ g) (t : Tree ℝ g h) : low t ∈ leaves t ∧ high t ∈ leaves t := by
  have ne := leaves_ne hg t
  simp [low,high,List.head?_eq_some_head ne,List.getLast?_eq_some_getLast ne]

theorem between_ends {g h} (hg : 2 ≤ g) (t : Tree ℝ g h) (ord : (leaves t).Pairwise (· < ·))
    (x : ℝ) (hx : x ∈ leaves t) : low t ≤ x ∧ x ≤ high t := by
  have ne := leaves_ne hg t
  have ext := Page.extreme_children (lo := id) (hi := id) ne (fun _ _ => le_rfl) ord x hx
  simpa [low,high,List.head?_eq_some_head ne,List.getLast?_eq_some_getLast ne] using ext

def buildPage {g h} (cs : List (Tree ℝ g h)) (ne : cs ≠ []) : Page ℝ (Tree ℝ g h) :=
  Page.build (Page.midpoint low high) (cs.head ne) (Nat.clog 2 cs.length) cs

theorem page_entries {g h} (cs : List (Tree ℝ g h)) (ne : cs ≠ []) :
    (buildPage cs ne).entries = cs :=
  Page.build_entries _ _ _ _ (List.length_pos_iff.mpr ne) (Nat.le_pow_clog (by decide) _)

theorem page_divides {g h} (hg : 2 ≤ g) (cs : List (Tree ℝ g h)) (ne : cs ≠ [])
    (sorted : (cs.flatMap leaves).Pairwise (· < ·)) : (buildPage cs ne).Divides low high := by
  have order := List.pairwise_flatMap.mp sorted
  apply Page.build_divides _ _ _ _ _ (List.length_pos_iff.mpr ne) (Nat.le_pow_clog (by decide) _)
  · intro z hz; exact (between_ends hg z (order.1 z hz) _ (ends_mem hg z).1).2
  · exact order.2.imp fun pair => pair _ (ends_mem hg _).2 _ (ends_mem hg _).1

def subtreeRoute {g} (hg : 2 ≤ g) : {h : ℕ} → Tree ℝ g h → Route NodeName
  | 0,x => .child (0,x) .stop
  | h+1,t =>
    let page := buildPage t.val (List.ne_nil_of_length_pos (by have := t.property.1; omega))
    .child (h+1,low t) (page.route (subtreeRoute hg)).layout

def Root.layout {g} (hg : 2 ≤ g) : Root ℝ g → Layout NodeName
  | .empty => .slot (0,0) .stop
  | .one x => (subtreeRoute hg (h := 0) x).layout
  | .node (h := h) cs deg =>
    let page := buildPage cs (List.ne_nil_of_length_pos (by omega))
    .slot (h+1,(cs.flatMap leaves).headD 0) (page.route (subtreeRoute hg)).layout

private theorem children_ordered {g h} (hg : 2 ≤ g) (cs : List (Tree ℝ g h)) (ne : cs ≠ [])
    (bucket : NodeName → Finset Point) (S : Finset Point) (D : Set ℝ) (conn : D.OrdConnected)
    (sorted : (cs.flatMap leaves).Pairwise (· < ·)) (inside : ∀ x ∈ cs.flatMap leaves, x ∈ D)
    (children : ∀ t ∈ cs, ∀ E : Set ℝ, E.OrdConnected → (∀ x ∈ leaves t, x ∈ E) →
       (((subtreeRoute hg t).layout).materialize bucket).Ordered S E) :
    (((buildPage cs ne).route (subtreeRoute hg)).layout.materialize bucket).Ordered S D := by
  apply Page.route_ordered _ low high _ _ _ (page_divides hg cs ne sorted) D conn
  all_goals rw [page_entries]
  · intro t ht
    exact (between_ends hg t ((List.pairwise_flatMap.mp sorted).1 t ht) _ (ends_mem hg t).1).2
  · intro t ht
    exact ⟨inside _ (List.mem_flatMap.mpr ⟨t,ht,(ends_mem hg t).1⟩),
      inside _ (List.mem_flatMap.mpr ⟨t,ht,(ends_mem hg t).2⟩)⟩
  · intro t ht E convex l r
    exact children t ht E convex fun x hx =>
      convex.out l r (between_ends hg t ((List.pairwise_flatMap.mp sorted).1 t ht) x hx)

theorem subtree_ordered {g} (hg : 2 ≤ g) (bucket : NodeName → Finset Point) (S : Finset Point)
    (live : ∀ u, bucket u ⊆ S) {h} (t : Tree ℝ g h) (D : Set ℝ) (conn : D.OrdConnected)
    (sorted : (leaves t).Pairwise (· < ·)) (inside : ∀ x ∈ leaves t, x ∈ D) :
    ((subtreeRoute hg t).layout.materialize bucket).Ordered S D := by
  induction h generalizing D with
  | zero => exact ⟨live _,trivial⟩
  | succ h ih =>
    refine ⟨live _,children_ordered hg t.val _ bucket S D conn sorted inside ?_⟩
    intro c hc E he allIn
    exact ih c E he ((List.pairwise_flatMap.mp sorted).1 c hc) allIn

/-- Supplies the strict separation precondition of the vertical/contact
queries from the actual leaf order, including the empty and singleton trees. -/
theorem Root.ordered_layout {g} (hg : 2 ≤ g) (t : Root ℝ g) (bucket : NodeName → Finset Point)
    (S : Finset Point) (live : ∀ u, bucket u ⊆ S) (sorted : t.keys.Pairwise (· < ·)) :
    ((t.layout hg).materialize bucket).Ordered S univ := by
  cases t with
  | empty => exact ⟨live _,trivial⟩
  | one x => exact ⟨live _,trivial⟩
  | node cs deg =>
    refine ⟨live _,children_ordered hg cs _ bucket S univ ordConnected_univ sorted (by simp) ?_⟩
    intro c hc E he allIn
    exact subtree_ordered hg bucket S live c E he ((List.pairwise_flatMap.mp sorted).1 c hc) allIn

end DCH.IntervalTree.BTree
