module

public import DCH.Columns.Dictionary
public import DCH.Kinetic.EpochStorage
import all Batteries.Recycling.RBTree.Basic
import all Batteries.Recycling.RBTree.Depth

/-! An ordered dictionary maps a real line to its most recent local handle.
Insertion replaces an older binding when a previously deleted line returns.
A lookup compares the two real coordinates lexicographically at each node. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.LineMap

open RBTree RBNode Cslib.Algorithms.Lean

abbrev Key := ℝ ×ₗ ℝ
abbrev Table := RBMap Key Address compare

def search (k : Key) : RBNode (Key × Address) → TimeM ℕ (Option Address)
  | .nil => ⟨none,1⟩
  | .node _ l (x,i) r =>
    match compare k x with
    | .lt => let z := search k l; ⟨z.ret,z.time+1⟩
    | .eq => ⟨some i,1⟩
    | .gt => let z := search k r; ⟨z.ret,z.time+1⟩

theorem search_spec (k : Key) (t : RBNode (Key × Address)) :
    (search k t).ret = (t.find? (fun x => compare k x.1)).map Prod.snd ∧ (search k t).time ≤ t.depth+1 := by
  induction t with
  | nil => exact ⟨rfl,le_rfl⟩
  | node c l rgt r ihl ihr =>
    obtain ⟨x,i⟩ := rgt
    cases h : compare k x <;> simp [search,RBNode.find?,h,ihl.1,ihr.1,depth] <;> omega

def lookup (t : Table) (p : Point) := search (toLex p) t.1

def write (t : Table) (p : Point) (i : Address) : TimeM ℕ Table :=
  let cmp := Ordering.byKey (Prod.fst (β := Address)) (compare (α := Key))
  let z := Columns.Tree.insert cmp (toLex p,i) t.1
  let wf : z.1.WF cmp := (Columns.Tree.insert_spec ..).1 ▸ t.2.insert
  ⟨⟨z.1,wf⟩,z.2⟩

theorem lookup_ok (t : Table) (p : Point) :
    (lookup t p).ret = t.find? (toLex p) ∧ (lookup t p).time ≤ 2*logBudget t.size+1 := by
  obtain ⟨get,cost⟩ := search_spec (toLex p) t.1
  have depth := t.2.depth_bound
  change t.1.depth ≤ 2*(t.size+1).log2 at depth
  rw [Nat.log2_eq_log_two] at depth
  have lg := Nat.log_le_clog 2 (t.size+1)
  refine ⟨get,?_⟩; change (search (toLex p) t.1).time ≤ _; unfold logBudget; omega

theorem write_ok (t : Table) (p : Point) (i : Address) :
    (write t p i).ret = t.insert (toLex p) i ∧ (write t p i).time ≤ 2*logBudget t.size+2 := by
  obtain ⟨eq,h⟩ := Columns.Tree.insert_spec (Ordering.byKey Prod.fst compare) (toLex p,i) t.1
  have depth := t.2.depth_bound
  change t.1.depth ≤ 2*(t.size+1).log2 at depth
  rw [Nat.log2_eq_log_two] at depth
  have lg := Nat.log_le_clog 2 (t.size+1)
  exact ⟨Subtype.ext eq,by change (Columns.Tree.insert _ _ _).2 ≤ _; unfold logBudget; omega⟩

theorem read_write (t : Table) (p q : Point) (i : Address) :
    ((write t p i).ret.find? (toLex q)) = if q=p then some i else t.find? (toLex q) := by
  rw [(write_ok ..).1,RBMap.find?_insert]
  simp only [compare_eq_iff_eq,toLex.injective.eq_iff]

theorem write_size (t : Table) (p : Point) (i : Address) : (write t p i).ret.size ≤ t.size+1 := by
  rw [(write_ok ..).1]
  have distinct (m : Table) : m.toList.Nodup := m.toList_sorted.imp (by
    intro a b h eq
    change cmpLT (Ordering.byKey Prod.fst (compare (α := Key))) a b at h
    have lt : a.1 < b.1 := compare_lt_iff_lt.mp h.1
    exact lt.ne (congrArg Prod.fst eq))
  let m := t.insert (toLex p) i
  have sub : m.toList.toFinset ⊆ insert (toLex p,i) t.toList.toFinset := by
    intro x hx; rw [List.mem_toFinset,RBMap.mem_toList_insert] at hx
    rcases hx with ⟨old,_⟩|eq
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr old)
    · exact Finset.mem_insert.mpr (.inl eq)
  have le := (Finset.card_le_card sub).trans (Finset.card_insert_le ..)
  rw [List.toFinset_card_of_nodup (distinct m),List.toFinset_card_of_nodup (distinct t)] at le
  exact le.trans_eq (by rw [RBMap.size_eq]) |>.trans' (by rw [RBMap.size_eq])

end DCH.Kinetic.LineMap
