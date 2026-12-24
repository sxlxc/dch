module
public import DCH.Unified.Merger.DisjointCore.Draft
public import DCH.Unified.Merger.MergerCharges
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open DCH.Merger DCH.Merger.Physical BridgeCode MergerReplace MergerCharges CertRefine
open DisjointCore
open scoped Classical

variable {I : Inputs} {side : Bool} {p : Point} {L : List Point}
  {old new A B : Finset Point} {before after_ ticks a b base per cap : ℕ}
local notation "J" => I.replace side p L
local notation "N" => 1 + List.length L + List.length (Inputs.report I J)

theorem extra_room : 4096 * (unitPrice + rate_sp * treeRate) ≤ extra_core :=
  (allowance _).property.trans (Nat.le_add_left _ 1)

/-- Specialize the trace payment to the occurrence price deposited at creation.
Any unused margin goes to the non-splitter instruction allowance. -/
theorem core_paid_trace {ops : List (ℕ × ℕ)}
    (edit : LegalReplace I side p L) (keep : PreservesSelections I J old new)
    (left : Ledger.Charges I J L old new false A) (right : Ledger.Charges I J L old new true B)
    (work : ticks + credit J new factor ≤ credit I old factor + a * (N) + b * (A.card+B.card))
    (trace : TreeBill.Trace before after_ ops)
    (fee : ∀ op ∈ ops, op.2 ≤ cap)
    (calls : ops.length ≤ base * (N) + per * (A.card+B.card))
    (room : b + cap*per ≤ 4096 * (unitPrice + rate_sp * treeRate)) :
    ticks + (ops.map Prod.fst).sum + priced extra_core J new after_ ≤
      priced extra_core I old before + (a + cap*base + 81*(unitPrice+extra_core)) * (N) := by
  let margin := unitPrice + extra_core - cap*per
  have enough := room.trans extra_room
  have pay := work.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (show b ≤ margin by unfold margin;omega)) _)
  have out := paid_trace edit keep left right pay trace fee calls
  have eq : margin + cap*per - unitPrice = extra_core := by unfold margin;omega
  simpa only [eq] using out

/-- Pay a direct two-archive telescope in the units of the persistent
potential. This accounts for its outer multiplier as well as the query price. -/
theorem core_paid_archive {x y : Data} {front rate : ℕ}
    (edit : LegalReplace I side p L) (keep : PreservesSelections I J old new)
    (left : Ledger.Charges I J L old new false A) (right : Ledger.Charges I J L old new true B)
    (work : ticks + credit J new factor ≤ credit I old factor + a * (N) + b * (A.card+B.card))
    (archive : front + y.reserve ≤ x.reserve + rate * ((N) + (A.card+B.card)))
    (localCost : b ≤ 4096*unitPrice) (perOrigin : rate ≤ 4096*treeRate) :
    ticks + front + priced extra_core J new y.reserve ≤ priced extra_core I old x.reserve +
      (a + (1+oracleCost)*rate + 81*(unitPrice+extra_core)) * (N) := by
  apply paid_scaled edit keep left right work (TreeBill.weighted archive)
    (per:=(1+oracleCost)*rate)
  · rw [← Nat.mul_assoc,Nat.mul_add]
  have le : 1+oracleCost ≤ rate_sp := Nat.add_le_add_left coreOracleCost_le _
  have price := Nat.mul_le_mul le perOrigin
  rw [Nat.mul_left_comm rate_sp 4096] at price
  have limit := extra_room
  rw [Nat.mul_add] at limit
  omega

end DCH.Unified.Merger.DisjointCoreFront
