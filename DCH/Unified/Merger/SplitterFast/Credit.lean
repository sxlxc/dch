module
public import DCH.Unified.Merger.SplitterFast.Ready
public import DCH.Splitter.FingerCredit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical


abbrev scale := Full.scale
def K_step : ℕ := 1000
def K_pot := C_split + 2*K_step
def sizeCredit (n : ℕ) := K_pot * SplitArray.potential n + 4*K_step*n + 4*K_step
def openPhi (xs : Entries) (p : ℕ) := scale*p + sizeCredit xs.length
def closedSinglePhi (n p moves : ℕ) := scale*p + (sizeCredit n - K_step*moves)
def C_open := 3*K_pot + 4*K_step

theorem openPhi_nil (p : ℕ) : openPhi [] p = scale*p + 4*K_step := by
  simp [openPhi,sizeCredit,SplitArray.potential]

theorem openPhi_le_linear (xs : Entries) (p : ℕ) :
    openPhi xs p ≤ scale*p + C_open*(1+xs.length) := by
  have h := Nat.mul_le_mul_left K_pot (show SplitArray.potential xs.length ≤ 3*xs.length by
    unfold SplitArray.potential;omega)
  rw [←Nat.mul_assoc,Nat.mul_comm K_pot 3] at h
  rw [openPhi,sizeCredit,C_open,Nat.add_mul,Nat.mul_add,Nat.mul_add (4*K_step)]
  omega

theorem sizeCredit_extend (n : ℕ) : sizeCredit (n+1) ≤ sizeCredit n + C_open := by
  have e := FingerTree.sizeCredit_extend n
  unfold FingerTree.sizeCredit at e
  have h := Nat.mul_le_mul_left K_pot
    (show SplitArray.potential (n+1) ≤ SplitArray.potential n + 3 by omega)
  rw [Nat.mul_add,Nat.mul_comm K_pot 3] at h
  rw [sizeCredit,sizeCredit,C_open,Nat.mul_succ]
  omega

theorem sizeCredit_delete (n : ℕ) : sizeCredit (n-1) ≤ sizeCredit n + C_open := by
  by_cases e : n = 0
  · simp [e]
  have h := Nat.mul_le_mul_left K_pot (SplitArray.delete_credit (Nat.pos_of_ne_zero e))
  rw [Nat.mul_add,Nat.mul_comm K_pot 3] at h
  have := Nat.mul_le_mul_left (4*K_step) (Nat.sub_le n 1)
  rw [sizeCredit,sizeCredit,C_open]
  omega

theorem sizeCredit_many (n k : ℕ) : sizeCredit (n+k) ≤ sizeCredit n + C_open*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := sizeCredit_extend (n+k)
    rw [Nat.mul_succ,←Nat.add_assoc];omega

theorem funded {n moves : ℕ} (h : moves ≤ 4*n+4) : K_step*moves ≤ sizeCredit n := by
  unfold sizeCredit K_step;omega

def splitAllowance := 3*K_pot + C_open + 4*K_step + 2*C_split + 8*K_step

theorem split_credit (a b moves : ℕ)
    (hm : moves ≤ 2*(min a b).log2 + 8) :
    sizeCredit (a+1) + sizeCredit b + K_step*moves +
      C_split*(1+Nat.log 2 (min a b+1)) ≤ sizeCredit (a+b) + splitAllowance := by
  have e := sizeCredit_extend a
  have le := Nat.mul_le_mul_left K_pot (SplitArray.split_credit a b)
  have lo : Nat.log 2 (min a b + 1) ≤ (min a b).log2 + 1 := by
    rw [← Nat.log2_eq_log_two]
    have up := Nat.log2_self_le (by omega : min a b+1 ≠ 0)
    by_cases z : min a b = 0
    · rw [z];decide
    have u := (Nat.le_log2 (by omega : 2*min a b ≠ 0)).mpr
      (up.trans (by omega : min a b+1 ≤ 2*min a b))
    simp only [Nat.log2_eq_log_two] at u ⊢
    rw [Nat.mul_comm 2,Nat.log_mul_base (by decide) z] at u
    exact u
  have fee := Nat.mul_le_mul_left C_split (Nat.add_le_add_left lo 1)
  simp only [Nat.mul_add,mul_one] at fee
  have bank : C_split * (min a b).log2 + 2*K_step*(min a b).log2 ≤
      K_pot * (3*(min a b).log2) := by
    rw [←Nat.add_mul];exact Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add, Nat.mul_comm K_pot 3] at le
  unfold sizeCredit at e ⊢
  rw [Nat.mul_add (4*K_step) a b,splitAllowance,Nat.mul_add C_split,mul_one]
  unfold K_step at *
  omega
