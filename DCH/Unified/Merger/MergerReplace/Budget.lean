module

public import DCH.Unified.Merger.MergerReplace.Representation
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerReplace
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step Item)
open Splitter (physSplitter firstPtr lastPtr OpenShape)
open scoped Classical

open FingerTree24Mut (C_pot_ins K_del)

private theorem aggregate (x y u v a b l r : ℕ)
    (hx : x + a*u ≤ (b+8)*l+33) (hy : y + a*v ≤ (b+8)*r+33)
    (hb : 16 ≤ b) :
    5+1+(x+1+(y+1+1)) + a*(v+u) ≤ a*0+(b+64)*(1+l+r) := by
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_zero,Nat.add_mul] at hx hy ⊢
  omega

private theorem settle (c e a b x y n w k r : ℕ)
    (cap : c = (x+1)*16+(e+r*41)+2048) (room : a*b ≤ e)
    (paid : w+a*k ≤ a*(b*n)) (cost : y ≤ 41*n) :
    w+(r*y+a*k) ≤ c*n := by
  rw [← Nat.mul_assoc] at paid
  have bound := Nat.mul_le_mul_right n (show a*b+r*41 ≤ c by omega)
  rw [Nat.add_mul,Nat.mul_assoc r] at bound
  have := Nat.mul_le_mul_left r cost
  omega

theorem Build.paid {I : Inputs} {x y u v : ℕ}
    (hx : x + C_pot_ins*u ≤ (Splitter.extendCost+8)*I.left.length+33)
    (hy : y + C_pot_ins*v ≤ (Splitter.extendCost+8)*I.right.length+33)
    (sel : Finset Point) :
    5+1+(x+1+(y+1+1)) + potential I sel (physSplitter.scale*v+(physSplitter.scale*u+0))
      ≤ treeCap*(1+I.left.length+I.right.length) := by
  have rate : 16 ≤ Splitter.extendCost := by unfold Splitter.extendCost;omega
  have h := Splitter.Full.scaled (aggregate _ _ _ _ _ _ _ _ hx hy rate)
  rw [Nat.mul_zero,Nat.zero_add,Nat.mul_add Splitter.Full.scale,← Nat.mul_assoc K_del] at h
  have fee := Splitter.Full.weighted (p:=0) (c:=oracleCost) (by rw [Nat.zero_add]; exact h :
    5+1+(x+1+(y+1+1)) + (Splitter.Full.scale*v+Splitter.Full.scale*u) ≤
      0 + K_del*(Splitter.extendCost+64)*(1+I.left.length+I.right.length))
  rw [Nat.zero_add] at fee
  have cert := credit_le I sel factor
  unfold factor at cert
  rw [Nat.add_zero (physSplitter.scale*u)]
  exact settle treeCap (allowance seedCost).val (1+oracleCost) (K_del*(Splitter.extendCost+64)) physSplitter.C
    (credit I sel factor) _ _ _ (1+unitPrice) rfl (allowance seedCost).property fee (by unfold factor;omega)

theorem Build.peak {I : Inputs} {base frame : Rows 10} {n : ℕ}
    (sz : n = base.keys.card+frame.keys.card)
    (bound : base.keys.card ≤ 1024*(1+I.left.length+I.right.length)) :
    n+2*(I.left.length+I.right.length)+4 ≤ treeCap*(1+I.left.length+I.right.length)+frame.keys.card := by
  have lo := treeCap_min
  have min : 1000 ≤ physSplitter.C := Splitter.Full.cap_min
  have h := Nat.mul_le_mul_right (1+I.left.length+I.right.length) (show 1030 ≤ treeCap by omega)
  omega

end DCH.Unified.Merger.MergerReplace
