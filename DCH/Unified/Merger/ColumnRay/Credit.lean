module
public import DCH.Unified.Merger.ColumnRay.SimSeek
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical

def rate_col := C_pot_split
def sizeRate := searchFee + C_split + Exact.seekFee true + Exact.seekFee false
def reserve (n p : ℕ) := rate_col*p + sizeRate*SplitArray.potential n
def cutFee := 6*sizeRate + cmp.cost + 27

theorem log_room (n : ℕ) :
    Nat.log 2 (n+2) ≤ n.log2 + 2 := by
  by_cases z : n = 0
  · subst n;decide
  have u := Nat.log_mono_right (b:=2) (show n+2 ≤ (n*2)*2 by omega)
  rw [Nat.log_mul_base (by decide) (by omega),Nat.log_mul_base (by decide) z] at u
  rw [Nat.log2_eq_log_two];exact u

theorem amortize {v : Window} {p q z k : ℕ}
    (bill : k + C_pot_split*(q+z) ≤ C_pot_split*p +
      C_split*(1+Nat.log 2 (v.small+1))) :
    probeCost v + 1 + k + reserve v.left.length q + reserve v.right.length z ≤
      reserve v.all.length p + cutFee := by
  have le := Nat.mul_le_mul_left sizeRate (SplitArray.split_credit v.left.length v.right.length)
  have a := Nat.mul_le_mul_left searchFee (log_room v.small)
  have b := Nat.mul_le_mul_left C_split ((Nat.log_mono_right (b:=2)
    (show v.small+1 ≤ v.small+2 by omega)).trans (log_room v.small))
  have small : sizeRate * v.small.log2 ≥ searchFee*v.small.log2 + C_split*v.small.log2 :=
    by simp only [sizeRate,Nat.add_mul];omega
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm sizeRate 3,
    Nat.mul_comm sizeRate 3] at le
  rw [Nat.mul_add,Nat.mul_comm searchFee 2] at a
  rw [Nat.mul_add,Nat.mul_comm C_split 2] at b
  rw [Nat.mul_add,Nat.mul_add C_split,mul_one] at bill
  rw [probeCost,Nat.mul_add,mul_one,reserve,reserve,reserve,Window.all,List.length_append,cutFee]
  unfold Window.small rate_col at *
  have eq : sizeRate ≥ searchFee + C_split := by unfold sizeRate;omega
  omega

theorem reserve_linear (n p : ℕ) :
    reserve n p ≤ rate_col*p + 3*sizeRate*n := by
  unfold reserve SplitArray.potential
  rw [Nat.mul_left_comm, Nat.mul_assoc 3]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))) _

end DCH.Unified.Merger.ColumnRay
