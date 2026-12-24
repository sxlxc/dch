module

public import DCH.Unified.Merger.MergerCharges.Application
public import DCH.Unified.Merger.MergerCharges.Reserve
public import DCH.Unified.Merger.MergerCharges.Tagged

/-!
# Amortized replacement charges

* `of_complete` extracts the two selection survival properties, row counts
  and publication budget. `Passes.preserves` projects both directions to
  one set of coordinates without assuming disjoint inputs.
* `native_departures` uses the geometric seed packet. `tagged_departures`
  transfers a classification of the actual departed indices through the
  symbolic comparison theorem. `symbolic_telescope` and `symbolic_cover`
  accept the public symbolic specification as a parameter.
* `charges_of_reestablish` converts the publication and matching tapes
  to disjoint ledger charges. `full_replace_archive` retains a separate
  archive reserve when its drop cannot be bounded locally.
* `full_replace_potential_bound` combines the measured renewal and report
  with a tree bill. `full_replace_fixed` specializes to the original
  representation. `priced_create` pays for a higher occurrence price.
* `replace_space_bound` accounts for simultaneous scratch allocations
  and `peak_max` combines successive framed peaks.

These are accounting statements. The caller supplies the correspondence
between its published records, selected origins, renewal tapes and search,
and the bounds for its other instructions and scratch allocations.
-/


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerCharges
open DCH.Merger DCH.Merger.Physical BridgeCode MergerReplace CertRefine
open scoped Classical

variable {I : Inputs} {side : Bool} {p : Point} {L : List Point} {old new : Finset Point}
local notation "J" => I.replace side p L
local notation "N" => 1 + List.length L + List.length (Inputs.report I J)

/-- Pay for an arbitrary sequence of splitter calls. An active call can
be assigned to a packet or report unit, or to a decreasing occurrence.
The coefficient includes both the call fee and the other local work. -/
theorem paid_trace {A B : Finset Point} {reserve reserve' ticks a b base per cap : ℕ}
    {ops : List (ℕ × ℕ)}
    (edit : LegalReplace I side p L) (keep : PreservesSelections I J old new)
    (left : Ledger.Charges I J L old new false A) (right : Ledger.Charges I J L old new true B)
    (work : ticks + credit J new factor ≤ credit I old factor + a * (N) + b * (A.card+B.card))
    (trace : TreeBill.Trace reserve reserve' ops)
    (fee : ∀ op ∈ ops, op.2 ≤ cap)
    (calls : ops.length ≤ base * (N) + per * (A.card+B.card)) :
    let extra := b + cap * per - unitPrice
    ticks + (ops.map Prod.fst).sum + priced extra J new reserve' ≤ priced extra I old reserve +
      (a + cap * base + 81 * (unitPrice+extra)) * (N) := by
  have cost := Nat.mul_le_mul_left cap calls
  rw [Nat.mul_add, ← Nat.mul_assoc cap base, ← Nat.mul_assoc cap per] at cost
  intro extra
  exact paid_scaled edit keep left right work (trace.bounded fee) cost
    (by unfold extra; omega)

end DCH.Unified.Merger.MergerCharges
