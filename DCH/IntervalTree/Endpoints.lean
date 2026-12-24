module

public import DCH.IntervalTree.BTreeCount
import Mathlib.Tactic

/-! Heightwise split counts for arbitrary insertion orders. Each cursor
identifies an existing leaf and a neighboring insertion position. The first
two endpoints initialize the root and repeated keys can reuse a leaf. -/

@[expose] public section
namespace DCH.IntervalTree.BTree
variable {α : Type*}

inductive Insert {g : ℕ} (hg : 2 ≤ g) : Root α g → Root α g → List ℕ → Prop
  | first (x : α) : Insert hg .empty (.one x) []
  | second (a b : α) : Insert hg (.one a) (Root.node (g := g) (h := 0) (α := α) [a,b] (by change 2 ≤ 2 ∧ 2 ≤ 2*g; omega)) []
  | secondLeft (a b : α) : Insert hg (.one a) (Root.node (g := g) (h := 0) (α := α) [b,a] (by change 2 ≤ 2 ∧ 2 ≤ 2*g; omega)) []
  | neighbor (p : Path α g 0) (x y : α) (right : Bool) :
      Insert hg (p.close x) (insertPair hg p (if right then x else y) (if right then y else x)).tree
        (insertPair hg p (if right then x else y) (if right then y else x)).splitHeights
  | reuse (t : Root α g) (x : α) (present : x ∈ t.keys) : Insert hg t t []

theorem Insert.count {g hg} {a b : Root α g} {splits} (step : Insert hg a b splits) (i : ℕ) :
    a.nodes i + splits.count i ≤ b.nodes i := by
  cases step with
  | first => simp [Root.nodes]
  | second | secondLeft =>
    by_cases hi : i = 0
    · subst i; change 1+0 ≤ 2; decide
    · simp [Root.nodes,nodes,hi]
  | neighbor p x y right =>
    cases right <;> simp only [Bool.false_eq_true,↓reduceIte]
    all_goals rw [close_nodes p i (x : Tree α g 0)]
    all_goals
      have cmp := insertPair_count hg p x y i
      have sym := insertPair_count hg p y x i
      simp only [nodes] at *
      omega
  | reuse => simp

/-- Holding a fixed cursor does not scan the child keys when a neighbor
is inserted. At each node the overflow branch splits exactly 2g+1 fields;
the representation copies sibling lists when reconstructed from a zipper. -/
theorem Insert.key_count {g hg} {a b : Root α g} {splits} (step : Insert hg a b splits) :
    a.keys.length ≤ b.keys.length ∧ b.keys.length ≤ a.keys.length + 1 := by
  have fill (p : Path α g 0) (x y : α) :
      (p.keys [x,y]).length = (p.keys [x]).length+1 ∧
      (p.keys [y,x]).length = (p.keys [x]).length+1 := by
    have addlen {h} (q : Path α g h) (L : List α) :
        (q.keys L).length = (q.keys []).length + L.length := by
      induction q generalizing L with
      | top => simp [Path.keys]; omega
      | up l r _ outer ih =>
        simp only [Path.keys]
        rw [ih (l.flatMap leaves ++ L ++ r.flatMap leaves),ih (l.flatMap leaves ++ [] ++ r.flatMap leaves)]
        simp; omega
    rw [addlen p [x,y],addlen p [x],addlen p [y,x]]
    simp [Nat.add_assoc]
  cases step with
  | first => simp [Root.keys]
  | second | secondLeft => change 1 ≤ 2 ∧ 2 ≤ 2; decide
  | neighbor p x y right =>
    rw [close_keys p (x : Tree α g 0)]
    have h₁ := insertPair_keys hg p (x : Tree α g 0) y
    have h₂ := insertPair_keys hg p (y : Tree α g 0) x
    cases right
    · change (p.keys [x]).length ≤ (insertPair hg p y x).tree.keys.length ∧ (insertPair hg p y x).tree.keys.length ≤ (p.keys [x]).length+1
      rw [h₂]
      change (p.keys [x]).length ≤ (p.keys [y,x]).length ∧ (p.keys [y,x]).length ≤ (p.keys [x]).length+1
      rw [(fill p x y).2]; omega
    · change (p.keys [x]).length ≤ (insertPair hg p x y).tree.keys.length ∧ (insertPair hg p x y).tree.keys.length ≤ (p.keys [x]).length+1
      rw [h₁]
      change (p.keys [x]).length ≤ (p.keys [x,y]).length ∧ (p.keys [x,y]).length ≤ (p.keys [x]).length+1
      rw [(fill p x y).1]; omega
  | reuse => omega

def Root.height {g} : Root α g → ℕ
  | .empty | .one _ => 0
  | .node (h := h) _ _ => h+1

/-- A B-tree root may have fewer than g children. All lower levels
receive the full g^i factor. At the actual root level allow one node. -/
theorem Root.node_count {g : ℕ} (hg : 2 ≤ g) (t : Root α g) (i : ℕ) :
    t.nodes i ≤ t.keys.length / g^i + 1 := by
  cases t with
  | empty => simp [Root.nodes]
  | one x =>
    change (if i = 0 then 1 else 0) ≤ 1 / g^i + 1
    split
    · exact Nat.le_add_left 1 _
    · exact Nat.zero_le _
  | node cs deg =>
    rename_i height
    have sum (xs : List (Tree α g height)) :
        (xs.map (BTree.nodes i)).sum*g^i ≤ (xs.flatMap leaves).length := by
      induction xs with
      | nil => simp
      | cons a xs ih =>
        simp only [List.map_cons,List.flatMap_cons,List.sum_cons,List.length_append,Nat.add_mul]
        exact Nat.add_le_add (nodes_weight i a) ih
    have div := (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < g) i)).mpr (sum cs)
    simp only [Root.nodes,Root.keys]
    split <;> omega

inductive History {g} (hg : 2 ≤ g) : Root α g → List (List ℕ) → Prop
  | empty : History hg .empty []
  | push (history : History hg t old) (call : Insert hg t u log) : History hg u (log::old)

theorem History.split_count {g hg} {t : Root α g} {logs} (history : History hg t logs) (i : ℕ) :
    logs.flatten.count i ≤ t.keys.length / g^i + 1 := by
  suffices h : logs.flatten.count i ≤ t.nodes i from h.trans (t.node_count hg i)
  induction history with
  | empty => simp
  | push old call ih =>
    have own := call.count i
    simp only [List.flatten_cons,List.count_append]
    omega

end DCH.IntervalTree.BTree
