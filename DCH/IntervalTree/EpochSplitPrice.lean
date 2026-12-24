module

public import DCH.IntervalTree.UnifiedCost
import Mathlib.Tactic

/-! Numerical epoch accounting for the actual addressed split history.
The exceptional root charge fits the linear initial epoch allowance.
All logarithmic secondary-insertion costs are included. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open BTree BTree.Addressed Parametric Kinetic BucketMemory
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

theorem cubic_le_epoch {j : ℕ} (hj : 16≤j) : j^3≤2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ (2:ℕ) n]; apply (show (n+1)^3≤2*n^3 by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
      ring_nf; omega).trans
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left 2 ih

theorem split_rate {j : ℕ} (hj : 256≤j) (hp : VerticalHeap H D) :
    (chunkSize j)*(3*rate hp (2*j^4)+56)≤(800*hp.factor+4000)*j := by
  let L := degreeLog j
  have ⟨lower,_,_,maxLog⟩ := epoch_logs (n:=0) hj (Nat.zero_le _)
  have lbound : L≤j := by unfold L degreeLog; have := Nat.log_lt_self 2 (show j≠0 by omega); omega
  have div := Nat.div_mul_le_self (j+1) L
  have product : chunkSize j*L≤3*j := by change (1+(j+1)/L)*L≤3*j; rw [Nat.add_mul,Nat.one_mul]; omega
  have logs : logBudget (2*j^4)≤10*L := by
    have bigger := Rebuild.logBudget_twice (n:=j^4) (m:=2*j^4) (Nat.le_succ _)
    change 5≤L at lower; change logBudget (j^4)≤9*L at maxLog; omega
  have coef := Nat.mul_le_mul_left (6*hp.factor+29) logs
  have lower' : 1≤L := by change 5≤L at lower; omega
  have pos := Nat.mul_le_mul_left (6*hp.factor+368) lower'
  have per : 3*rate hp (2*j^4)+56≤(200*hp.factor+1300)*L := by unfold rate; nlinarith
  have two := Nat.mul_le_mul_left (chunkSize j) per
  have weighted := Nat.mul_le_mul_left (200*hp.factor+1300) product
  nlinarith

theorem split_epoch_work {j : ℕ} (hj : 256≤j) (hp : VerticalHeap H D) (xs : List ℝ) (room : xs.length≤2^(j+6)) :
    let U := unitsHistory (degree j) (chunkSize j) (blockCap j) xs
    U*(3*rate hp (2*j^4)+56)≤1100000*(xs.length+2^j)*((800*hp.factor+4000)*j) := by
  let g := degree j
  let h := chunkSize j
  let b := blockCap j
  let root := (Addressed.run g xs).ret.root.forget
  have hg := (epoch_parameters hj).1
  have pos := (epoch_parameters hj).2.2.1
  have small : root.keys.length≤xs.length := by change (Addressed.run (degree j) xs).ret.root.forget.keys.length ≤ xs.length; rw [(run_ok hg xs).2]; exact Cached.Root.run_size hg xs
  have depth := (Cached.Root.bounds hg root (run_ok hg xs).1.1).1.trans (Nat.add_le_add_right (Nat.log_mono_right small) 1)
  have data := epoch_logs hj room
  have height : root.height≤4*j := by
    have lv := data.2.2.1
    have p := Nat.mul_le_mul_left (Nat.log g xs.length+2) (show 1≤degreeLog j from (by omega : 1≤5).trans data.1)
    change root.height≤Nat.log g xs.length+1 at depth; change (Nat.log g xs.length+2)*degreeLog j≤4*j at lv; omega
  have cap : b≤j^2 := by
    have p := (epoch_blocks (n:=0) hj (Nat.zero_le _)).2.2
    change b*(Nat.log 2 j+1)≤j^2 at p
    exact (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)).trans p
  have power := cubic_le_epoch (show 16≤j by omega)
  have expensive := Nat.mul_le_mul height cap
  have hb : root.height*b≤4*2^j := by nlinarith
  have q := history_work hg pos b xs
  change unitsHistory g h b xs≤65537*(root.keys.length*(14*h+2))+root.height*(b*(2*(2*h))) at q
  have head := Nat.mul_le_mul_right (14*h+2) small
  have tail := Nat.mul_le_mul_right (4*h) hb
  have hpos : 1≤h := pos
  have h1 : root.keys.length*(14*h+2)≤16*(xs.length*h) := by
    calc
      _ ≤ xs.length*(14*h+2) := head
      _ ≤ xs.length*(16*h) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have h2 : root.height*(b*(2*(2*h)))≤16*(2^j*h) := by
    calc
      _ = root.height*b*(4*h) := by ring
      _ ≤ 4*2^j*(4*h) := tail
      _ = _ := by ring
  have h3 := Nat.mul_le_mul_left 65537 h1
  have total : unitsHistory g h b xs≤1100000*(xs.length+2^j)*h := by
    apply q.trans ((Nat.add_le_add h3 h2).trans ?_)
    calc
      _ ≤ 1100000*(xs.length*h)+1100000*(2^j*h) := Nat.add_le_add
        (by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide : 65537*16≤1100000))
        (Nat.mul_le_mul_right _ (by decide : 16≤1100000))
      _ = _ := by ring
  have step := Nat.mul_le_mul_right (3*rate hp (2*j^4)+56) total
  have rateBound := Nat.mul_le_mul_left (1100000*(xs.length+2^j)) (split_rate hj hp)
  change unitsHistory g h b xs*(3*rate hp (2*j^4)+56)≤_
  change 1100000*(xs.length+2^j)*(h*(3*rate hp (2*j^4)+56))≤_ at rateBound
  exact step.trans ((Nat.mul_assoc ..).le.trans rateBound)

end DCH.IntervalTree.Maintenance
