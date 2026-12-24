module

public import DCH.IntervalTree.MixedBudget
import Mathlib.Tactic

/-! The initial split allowance can be bounded by the height of the final
addressed tree and the capacity of one block. This matters when estimating
physical peak storage by work on a short history in a large epoch. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance
open Parametric Kinetic BTree Cslib.Algorithms.Lean BucketMemory
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

private theorem price_units {n h b height count used : ℕ} (pos : 1≤h)
    (small : count≤n)
    (cost : used≤65537*(count*(14*h+2))+height*(b*(2*(2*h)))) :
    used≤1100000*(n+height*b)*h := by
  have head := Nat.mul_le_mul small (show 14*h+2≤16*h by omega)
  have a := Nat.mul_le_mul_left 65537 head
  exact cost.trans ((Nat.add_le_add_right a _).trans (by ring_nf;omega))

theorem clock_height (hp : VerticalHeap H D) {j} (big : 256≤j) (xs : List ℝ)
    (room : xs.length≤2^(j+6)) :
    let root := (Addressed.run (degree j) xs).ret.root.forget
    clock hp j xs≤(1100001*(800*hp.factor+4000))*(xs.length+root.height*blockCap j)*j := by
  let root := (Addressed.run (degree j) xs).ret.root.forget
  let n := xs.length+root.height*blockCap j
  let rate_ := (800*hp.factor+4000)*j
  obtain ⟨g,_,pos,_⟩ := epoch_parameters big
  have small : root.keys.length≤xs.length := by
    unfold root
    rw [(Addressed.run_ok g xs).2]
    exact Cached.Root.run_size g xs
  have charge := price_units pos small (history_work g pos (blockCap j) xs)
  have split := (Nat.mul_le_mul_right (3*rate hp (2*j^4)+56) charge).trans
    ((Nat.mul_assoc ..).le.trans (Nat.mul_le_mul_left _ (split_rate big hp)))
  have first := Nat.add_le_add_right (Addressed.endpoint_work big xs room) (xs.length*(70*j))
  have cost : xs.length*(140*j)+xs.length*(70*j)≤n*rate_ := by
    rw [←Nat.mul_add,←Nat.add_mul]
    exact Nat.mul_le_mul (Nat.le_add_right ..) (Nat.mul_le_mul_right _ (by omega))
  exact (Nat.add_le_add (first.trans cost) split).trans (by
    change n*rate_+1100000*n*rate_≤1100001*(800*hp.factor+4000)*n*j
    unfold rate_;ring_nf;exact le_rfl)

theorem endpoint_overhead {j} (big : 256≤j) (xs : List ℝ) (room : xs.length≤2^(j+6)) :
    let root := (Addressed.run (degree j) xs).ret.root.forget
    root.height*blockCap j≤4*j^3 := by
  let root := (Addressed.run (degree j) xs).ret.root.forget
  have g := (epoch_parameters big).1
  have small : root.keys.length≤xs.length := by
    unfold root
    rw [(Addressed.run_ok g xs).2]
    exact Cached.Root.run_size g xs
  have depth := (Cached.Root.bounds g root (Addressed.run_ok g xs).1.1).1.trans
    (Nat.add_le_add_right (Nat.log_mono_right small) 1)
  obtain ⟨positive,_,limit,_⟩ := epoch_logs big room
  have one := Nat.mul_le_mul_left (Nat.log (degree j) xs.length+2)
    (show 1≤degreeLog j by omega)
  have height : root.height≤4*j := by omega
  have cap := (epoch_blocks (n:=0) big (Nat.zero_le _)).2.2
  have width : blockCap j≤j^2 := (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)).trans cap
  exact (Nat.mul_le_mul height width).trans_eq (by ring)

theorem SecondaryCall.History.compact {j hp point tag t as time fs}
    (run : History (H:=H) (D:=D) hp point tag j (start hp) as t time fs)
    (big : 256≤j) (mon : Monotone D) (room : 2*(as.map chunks).sum≤2^(j+6)) :
    time≤(1100001*(800*hp.factor+4000))*(2*(as.map chunks).sum+4*j^3)*j+bill hp tag j as fs := by
  let xs := (as.flatMap endpoints).reverse
  have len : xs.length=2*(as.map chunks).sum := by unfold xs;rw [List.length_reverse,stream_length]
  have bound := len.le.trans room
  obtain ⟨_,U,all⟩ := run.price big mon [] rfl (by simp only [List.length_nil,Nat.zero_add,stream_length];exact room)
  have pay := all U (Finset.Subset.refl _)
  simp only [empty_bank,Nat.zero_add,List.append_nil] at pay
  have grow := Nat.add_le_add len.le (endpoint_overhead big xs bound)
  have cap := (clock_height hp big xs bound).trans
    (Nat.mul_le_mul_right j (Nat.mul_le_mul_left _ grow))
  exact (Nat.le_add_right time _).trans ((Nat.le_add_right _ _).trans
    (pay.trans (Nat.add_le_add_right cap _)))

end DCH.IntervalTree.Maintenance
