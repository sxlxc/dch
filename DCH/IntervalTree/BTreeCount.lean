module

public import DCH.IntervalTree.BTree
import Mathlib.Tactic

/-! Each split at level i adds one node there. At most one more node can
appear there, when the root grows. The size of every non-root subtree at
that level is at least g^i, so old splits remain paid by extant leaves. -/

@[expose] public section
namespace DCH.IntervalTree.BTree
variable {α : Type*}

def nodes {g} (i : ℕ) : {h : ℕ} → Tree α g h → ℕ
  | 0,_ => if i = 0 then 1 else 0
  | h+1,t => (if i = h+1 then 1 else 0) + (t.val.map (nodes i)).sum

def Root.nodes {g} (i : ℕ) : Root α g → ℕ
  | .empty => 0
  | .one _ => if i = 0 then 1 else 0
  | .node (h := h) cs _ => (if i = h+1 then 1 else 0) + (cs.map (BTree.nodes i)).sum

def Path.nodes {g h} (i : ℕ) : Path α g h → ℕ
  | .top (h := h) l r _ => (if i = h+1 then 1 else 0) + (l.map (BTree.nodes i)).sum + (r.map (BTree.nodes i)).sum
  | .up (h := h) l r _ out => out.nodes i + (if i = h+1 then 1 else 0) +
      (l.map (BTree.nodes i)).sum + (r.map (BTree.nodes i)).sum

theorem close_nodes {g h} (p : Path α g h) (i : ℕ) (v : Tree α g h) :
    (p.close v).nodes i = p.nodes i + nodes i v := by
  induction p with
  | top => simp [Path.close,Root.nodes,Path.nodes]; omega
  | up l r degree outer ih =>
    let a : Tree α g (_+1) := ⟨l++v::r,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using degree⟩
    change (outer.close a).nodes i = _
    rw [ih]
    simp [Path.nodes,a,nodes]; omega

private theorem sum_halves {g h} (cs : List (Tree α g h)) (full : cs.length = 2*g+1) (hg : 2 ≤ g) (i : ℕ) :
    nodes i (halves cs full hg).1 + nodes i (halves cs full hg).2 =
      2*(if i = h+1 then 1 else 0) + (cs.map (nodes i)).sum := by
  have eq : ((cs.take g).map (nodes i)).sum + ((cs.drop g).map (nodes i)).sum = (cs.map (nodes i)).sum := by
    rw [←List.sum_append,←List.map_append,List.take_append_drop]
  simp only [halves,nodes]
  omega

theorem insertPair_count {g h} (hg : 2 ≤ g) (path : Path α g h) (a b : Tree α g h) (i : ℕ) :
    let recs := insertPair hg path a b
    path.nodes i + nodes i a + nodes i b + recs.splitHeights.count i ≤ recs.tree.nodes i := by
  induction path with
  | top l r deg =>
    rw [insertPair]
    dsimp only
    split
    · simp [Root.nodes,Path.nodes]; omega
    · rename_i full
      have n : (l++a::b::r).length = 2*g+1 := by simp at *; omega
      have eq := sum_halves (l++a::b::r) n hg i
      simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at eq
      simp [Root.nodes,Path.nodes,List.count_singleton]
      split_ifs at * <;> omega
  | up l r deg outer ih =>
    rw [insertPair]
    dsimp only
    split
    · rename_i fits
      let cs : Tree α g (_+1) := ⟨l++a::b::r,by simp at *; omega,fits⟩
      change _ + _ + _ + 0 ≤ (outer.close cs).nodes i
      rw [close_nodes]
      simp [Path.nodes,cs,nodes]; omega
    · rename_i full
      have n : (l++a::b::r).length = 2*g+1 := by simp at *; omega
      have eq := sum_halves (l++a::b::r) n hg i
      have above := ih (halves _ n hg).1 (halves _ n hg).2
      simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at eq
      simp [Path.nodes,List.count_cons]
      split_ifs at * <;> omega

theorem nodes_above {g h} (i : ℕ) (t : Tree α g h) (lt : h < i) : nodes i t = 0 := by
  induction h with
  | zero => simp [nodes,(Nat.ne_of_gt lt)]
  | succ h ih =>
    rw [nodes,ite_eq_right (Nat.ne_of_gt lt)]
    simp only [Nat.zero_add,List.sum_eq_zero_iff,List.mem_map]
    rintro _ ⟨t,_,rfl⟩
    exact ih _ (by omega)

theorem nodes_weight {g h} (i : ℕ) (t : Tree α g h) :
    nodes i t * g^i ≤ (leaves t).length := by
  induction h with
  | zero =>
    by_cases zero : i = 0
    · subst i; exact le_refl 1
    · simp [nodes,leaves,zero]
  | succ h ih =>
    by_cases same : i = h+1
    · subst i
      have none : (t.val.map (nodes (h+1))).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro v hv
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hv
        exact nodes_above _ _ (Nat.lt_succ_self h)
      rw [nodes,ite_eq_left rfl,none,add_zero,one_mul]
      exact weight t
    · rw [nodes,ite_eq_right same,zero_add,leaves,List.length_flatMap]
      have agg (ts : List (Tree α g h)) :
          (ts.map (nodes i)).sum * g^i ≤ (ts.map (fun x => (leaves x).length)).sum := by
        induction ts with
        | nil => simp
        | cons x xs hj => simp only [List.map_cons,List.sum_cons,Nat.add_mul]; exact Nat.add_le_add (ih x) hj
      exact agg _

end DCH.IntervalTree.BTree
