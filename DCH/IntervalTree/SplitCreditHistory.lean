module

public import DCH.IntervalTree.SplitCreditWeight
public import DCH.IntervalTree.EpochSplitPrice
import Mathlib.Tactic

/-! A fixed allowance per key and one allowance for root growth suffice for every prefix of the epoch. -/
@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance.SplitCredit
open BTree Kinetic
open scoped Classical
variable {g h b j : ℕ}

abbrev root (g : ℕ) (xs : List ℝ) := (Addressed.run g xs).ret.root.forget

theorem churn (hg : 2≤g) (pos : 0<h) (b : ℕ) (xs past : List ℝ) :
    unitsHistory g h b (xs++past)+weight g h b (root g past) ≤
      unitsHistory g h b past+weight g h b (root g (xs++past)) := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have step := charge hg pos b _ (Addressed.run_ok hg (xs++past)).1 x
    simp only [List.cons_append,unitsHistory,root,Addressed.run] at ih step ⊢
    omega

theorem population (hg : 2≤g) (xs past : List ℝ) :
    (root g (xs++past)).keys.length≤(root g past).keys.length+xs.length := by
  have size (ys) : (root g ys).keys.length=ys.toFinset.card := by
    unfold root
    rw [(Addressed.run_ok hg ys).2]
    have ⟨valid,keys⟩ := Cached.Root.run_correct hg ys
    rw [←List.toFinset_card_of_nodup (Cached.Root.bounds hg _ valid).2.2,keys]
  rw [size,size,List.toFinset_append,Finset.union_comm]
  exact (Finset.card_union_le ..).trans (Nat.add_le_add_left (List.toFinset_card_le _) _)

def perKey (j : ℕ) := 65537*(14*chunkSize j+2)
def initial (j : ℕ) := 4*j*(blockCap j*(2*(2*chunkSize j)))
def spent (j : ℕ) := weight (degree j) (chunkSize j) (blockCap j)
def remaining (j : ℕ) (t : Cached.Root) := initial j + t.keys.length * perKey j - spent j t

theorem sufficient (big : 256≤j) (xs : List ℝ) (room : xs.length≤2^(j+6)) :
    let t := root (degree j) xs
    spent j t ≤ initial j + t.keys.length * perKey j := by
  let g := degree j
  let t := root g xs
  have hg : 2≤g := (epoch_parameters big).1
  have size : t.keys.length≤xs.length := by
    unfold t root;rw [(Addressed.run_ok hg xs).2];exact Cached.Root.run_size hg xs
  have ok : t.Valid g := (Addressed.run_ok hg xs).1.1
  have depth := (Cached.Root.bounds hg t ok).1.trans (Nat.add_le_add_right (Nat.log_mono_right size) 1)
  obtain ⟨positive,_,limit,_⟩ := epoch_logs big room
  have one := Nat.mul_le_mul_left (Nat.log (degree j) xs.length+2) (show 1≤degreeLog j by omega)
  have height : t.height≤4*j := by unfold g at depth;omega
  have cap := weight_limit (h:=chunkSize j) (b:=blockCap j) hg t ok
  apply cap.trans
  rw [initial,perKey,Nat.add_comm (4*j*_)]
  exact Nat.add_le_add (by rw [mul_left_comm]) (Nat.mul_le_mul_right _ height)

theorem paid (big : 256≤j) (xs past : List ℝ) (room : (xs++past).length≤2^(j+6)) :
    let g := degree j
    let history := unitsHistory g (chunkSize j) (blockCap j)
    history (xs++past)+remaining j (root g (xs++past)) ≤
      history past+remaining j (root g past)+xs.length*perKey j := by
  obtain ⟨hg,_,pos,_⟩ := epoch_parameters big
  have change := churn hg pos (blockCap j) xs past
  have size := Nat.mul_le_mul_right (perKey j) (population hg xs past)
  rw [Nat.add_mul] at size
  have after := sufficient big (xs++past) room
  dsimp only [remaining,spent] at after ⊢
  omega

end DCH.IntervalTree.Maintenance.SplitCredit
