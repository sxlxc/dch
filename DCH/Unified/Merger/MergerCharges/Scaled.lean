module

public import DCH.Unified.Merger.MergerReplace.Renew
public import DCH.Unified.Merger.MergerCharges.Trees


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerCharges
open DCH.Merger DCH.Merger.Physical BridgeCode MergerReplace CertRefine
open scoped Classical

variable {I : Inputs} {side : Bool} {p : Point} {L : List Point} {old new : Finset Point}
local notation "J" => I.replace side p L
local notation "N" => 1 + List.length L + List.length (Inputs.report I J)

/-- Increase just the occurrence and concealed credit price. The
splitter reserve stays in exactly the units of the physical contract. -/
def priced (extra : ℕ) (I : Inputs) (sel : Finset Point) (reserve : ℕ) :=
  potential I sel reserve + extra * credit I sel factor

@[simp] theorem priced_zero (I : Inputs) (sel : Finset Point) (reserve : ℕ) :
    priced 0 I sel reserve = potential I sel reserve := by simp [priced]

/-- The additional initial deposit is linear, at either choice of scale. -/
theorem priced_create {work reserve C extra : ℕ}
    (init : work + potential I old reserve ≤ C * (1+I.left.length+I.right.length)) :
    work + priced extra I old reserve ≤
      (C + extra*41) * (1+I.left.length+I.right.length) := by
  have c := credit_le I old factor
  unfold factor at c
  have le := Nat.mul_le_mul_left extra (show credit I old factor ≤
      41 * (1+I.left.length+I.right.length) by unfold factor; omega)
  rw [priced,← Nat.add_assoc,Nat.add_mul,Nat.mul_assoc extra]
  exact Nat.add_le_add init le

private theorem settle {x y before after_ w t n z a b u e fee : ℕ}
    (drop : y + z ≤ x + 81*n)
    (bill : w + y + fee ≤ x + a*n + b*z)
    (trees : t + after_ ≤ before + fee)
    (room : b ≤ u + e) :
    w + t + ((1+u)*y + after_ + e*y) ≤
      (1+u)*x + before + e*x + (a + 81*(u+e))*n := by
  have h := Nat.mul_le_mul_left (u+e) drop
  have k := Nat.mul_le_mul_right z room
  rw [Nat.mul_add, Nat.mul_add (u+e) x, ← Nat.mul_assoc (u+e) 81, Nat.mul_comm (u+e) 81,
    Nat.add_mul u e y, Nat.add_mul u e x] at h
  rw [Nat.add_mul 1 u y, Nat.add_mul 1 u x, Nat.one_mul, Nat.one_mul, Nat.add_mul a]
  omega

variable {A B : Finset Point} {reserve reserve' ticks trees fee extra a b : ℕ}

/-- The affine charge coefficient may include the entire splitter batch.
With zero extra price this is the original ledger, provided the coefficient fits
its verified unit price. -/
theorem paid_scaled (edit : LegalReplace I side p L) (keep : PreservesSelections I J old new)
    (left : Ledger.Charges I J L old new false A) (right : Ledger.Charges I J L old new true B)
    (work : ticks + credit J new factor ≤ credit I old factor + a * (N) + b * (A.card+B.card))
    (split : TreeBill reserve reserve' trees fee)
    {base per : ℕ} (budget : fee ≤ base * (N) + per * (A.card+B.card))
    (room : b + per ≤ unitPrice + extra) :
    ticks + trees + priced extra J new reserve' ≤ priced extra I old reserve +
      (a + base + 81 * (unitPrice+extra)) * (N) := by
  have drop := Ledger.pay edit keep left right
  have h := settle (x:=credit I old factor) (y:=credit J new factor) (w:=ticks)
    (t:=trees) (before:=(1+oracleCost)*reserve) (after_:=(1+oracleCost)*reserve')
    (n:=N) (z:=A.card+B.card) (a:=a+base) (b:=b+per) (u:=unitPrice) (e:=extra) (fee:=fee)
    (by omega) (by rw [Nat.add_mul a, Nat.add_mul b]; omega)
    split room
  exact h

theorem paid_fixed (edit : LegalReplace I side p L) (keep : PreservesSelections I J old new)
    (left : Ledger.Charges I J L old new false A) (right : Ledger.Charges I J L old new true B)
    (work : ticks + credit J new factor ≤ credit I old factor + a * (N) + b * (A.card+B.card))
    (split : TreeBill reserve reserve' trees fee)
    {base per : ℕ} (budget : fee ≤ base * (N) + per * (A.card+B.card))
    (room : b + per ≤ unitPrice) :
    ticks + trees + potential J new reserve' ≤ potential I old reserve +
      (a + base + 81 * unitPrice) * (N) := by
  simpa only [priced_zero,Nat.add_zero] using paid_scaled (extra:=0)
    edit keep left right work split budget room

/-- General coverage constants. Taking k = 8, m = 1, rate = unitPrice
and extra = 0 recovers the 90-unit clock of Ledger.paid. -/
theorem paid_general {k m rate size : ℕ}
    (edit : LegalReplace I side p L) (keep : PreservesSelections I J old new)
    (left : Ledger.Charges I J L old new false A) (right : Ledger.Charges I J L old new true B)
    (cover : size ≤ k * (N) + m * (A.card+B.card))
    (bill : ticks + credit J new factor ≤ credit I old factor + rate * ((N) + size))
    (room : rate*m ≤ unitPrice + extra) (reserve : ℕ) :
    ticks + priced extra J new reserve ≤ priced extra I old reserve +
      (rate * (1+k) + 81 * (unitPrice+extra)) * (N) := by
  have h := Nat.mul_le_mul_left rate (Nat.add_le_add_left cover (N))
  rw [← Nat.add_assoc, show (N) + k * (N) = (1+k) * (N) by rw [Nat.add_mul, Nat.one_mul],
    Nat.mul_add rate _ (m * _), ← Nat.mul_assoc rate (1+k), ← Nat.mul_assoc rate m] at h
  have full : ticks + credit J new factor ≤ credit I old factor +
      rate * (1+k) * (N) + rate*m*(A.card+B.card) := by omega
  simpa only [Nat.add_zero] using paid_scaled (extra:=extra) edit keep left right full
    (TreeBill.idle reserve) (base:=0) (per:=0) (Nat.zero_le _) (by simpa using room)

end DCH.Unified.Merger.MergerCharges

namespace DCH.Unified.Merger.MergerReplace.Ledger

alias paid_scaled := MergerCharges.paid_scaled
alias paid_general := MergerCharges.paid_general

end DCH.Unified.Merger.MergerReplace.Ledger
