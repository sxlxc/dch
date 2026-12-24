module
public import DCH.Unified.Merger.ColumnRay.Credit
import Mathlib.Tactic

/-! Each unfinished column search holds two endpoint fingers. Both split
branches divide its interior exactly, including when the contact scans
shrink the two child intervals further. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp ColumnRay
open scoped Classical

structure Span where
  lo : ℕ
  hi : ℕ

namespace Span
variable {d : Span} {k : ℕ}

def left (d : Span) (k : ℕ) : Span := ⟨d.lo,k⟩
def right (d : Span) (k : ℕ) : Span := ⟨k-1,d.hi⟩
def width (d : Span) := d.hi - d.lo - 1
def small (d : Span) (k : ℕ) := min (d.left k).width (d.right k).width
def pay (d : Span) := Exact.seekFee true * SplitArray.potential d.width
def cost (d : Span) (k : ℕ) := Exact.seekFee true * (1 + Nat.log 2 (d.small k + 2))
def perSplit := 6 * Exact.seekFee true

theorem near (hl : d.lo < k) (hr : k ≤ d.hi) :
    Nat.dist d.lo k + 1 ≤ d.small k + 2 ∨ Nat.dist d.hi k + 1 ≤ d.small k + 2 := by
  unfold small width left right Nat.dist
  dsimp
  omega

theorem pay_le (d : Span) : d.pay ≤ 3 * Exact.seekFee true * d.width := by
  rw [pay,SplitArray.potential,Nat.mul_left_comm,Nat.mul_assoc 3]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le ..))

theorem split (hl : d.lo < k) (hr : k ≤ d.hi) :
    d.cost k + (d.left k).pay + (d.right k).pay ≤ d.pay + perSplit := by
  have sum : (d.left k).width + (d.right k).width = d.width := by
    unfold width left right
    dsimp
    omega
  have cp := SplitArray.split_credit (d.left k).width (d.right k).width
  rw [sum] at cp
  have log := log_room (d.small k)
  rw [cost,pay,pay,pay,perSplit,Nat.mul_comm 6,←Nat.mul_add,←Nat.mul_add,←Nat.mul_add]
  apply Nat.mul_le_mul_left
  unfold small at *
  omega

end Span

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
