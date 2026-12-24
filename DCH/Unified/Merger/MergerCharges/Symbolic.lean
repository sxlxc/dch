module

public import DCH.Unified.Merger.MergerCharges.Full


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerCharges
open DCH.Merger DCH.Merger.Physical BridgeCode MergerReplace CertRefine
open scoped Classical

open MergerBands
variable {I : Inputs} {side : Bool} {p : Point} {L : List Point} {old new : Finset Point}
local notation "J" => I.replace side p L
local notation "N" => 1 + List.length L + List.length (Inputs.report I J)

/-- The selection-independent phase decrease used by the symbolic
bridge meter is a genuine decrease at the physical price as well. -/
theorem lift_zero {K : Inputs} {g : Bool} {x : Point}
    (fall : departureCredit I K g ∅ ∅ 0 x) (old new : Finset Point) :
    departureCredit I K g old new factor x := by
  unfold departureCredit phase at fall ⊢
  split_ifs at * <;> simp_all only [factor,Phase.credit] <;> omega

/-- Apply this with Direct.Symbolic.Online.Search.specification. Keep
the abstract potential for any part of the trace which has no identified
physical phase decrease. The multiplier is an arbitrary simulation cost. -/
theorem symbolic_telescope {σ : Type} {ops : Operations σ}
    {rep : σ → Inputs → LocatorTable → Prop} {bank : σ → ℕ} {C : ℕ}
    (spec : DCH.Merger.Spec ops rep bank C) {v : σ} {loc : LocatorTable} {out : CallResult σ}
    (ready : rep v I loc) (edit : LegalReplace I side p L)
    (call : ops.replace v side (loc.locate p) L out)
    {work ticks phi phi' rate scale : ℕ}
    (localBill : ticks + phi' ≤ phi + rate * (N))
    (matched : work ≤ ticks + scale * out.time) :
    ∃ next, rep out.state J next ∧ out.output = (I.report J).map next.locate ∧
      (∀ x ∈ I.visible, x ∈ (J).visible → next.locate x = loc.locate x) ∧
      work + (phi' + scale * bank out.state) ≤
        phi + scale * bank v + (rate + scale*C) * (N) := by
  obtain ⟨next,ok,order,stable,bill,_⟩ := spec.replace_correct v I loc ready side p L edit out call
  refine ⟨next,ok,order,stable,?_⟩
  rw [order,List.length_map] at bill
  have h := Nat.mul_le_mul_left scale bill
  rw [Nat.mul_add,Nat.mul_add scale (bank v),← Nat.mul_assoc scale C] at h
  rw [Nat.add_mul rate]
  omega

/-- A simulation preserving the change in certificate potential can
instead use the physical ledger alone. The two comparisons are on the
same execution and refer to its actual input and output states. -/
theorem symbolic_cover {σ : Type} {ops : Operations σ}
    {rep : σ → Inputs → LocatorTable → Prop} {balance : σ → ℕ} {C : ℕ}
    (spec : DCH.Merger.Spec ops rep balance C) {v : σ} {loc : LocatorTable} {out : CallResult σ}
    (ready : rep v I loc) (edit : LegalReplace I side p L)
    (call : ops.replace v side (loc.locate p) L out)
    {w : Renew.Window} {r : SearchResult} {scale base copies : ℕ}
    (matched : w.size + r.departures.length ≤ base * (N) + scale * out.time)
    (transfer : scale * balance v + copies * bridgePotential J new factor ≤
      scale * balance out.state + copies * bridgePotential I old factor) :
    w.size + r.departures.length ≤ (base + scale*C + 80*copies) * (N) +
      (40*copies) * count I J L old new := by
  obtain ⟨_,_,order,_,time,_⟩ := spec.replace_correct v I loc ready side p L edit out call
  rw [order,List.length_map] at time
  have price := Nat.mul_le_mul_left scale time
  rw [Nat.mul_add,Nat.mul_add scale (balance v),← Nat.mul_assoc scale C] at price
  have h : bridgePotential I old factor ≤
      bridgePotential J new factor + (80*(N) + 40*count I J L old new) := by
    change bank I old false + bank I old true ≤ bank J new false + bank J new true + _
    have l := bank_bound I J L old new false
    have u := bank_bound I J L old new true
    unfold count
    omega
  have g := Nat.mul_le_mul_left copies h
  rw [Nat.mul_add,Nat.mul_add copies (80*_),
    ← Nat.mul_assoc copies 80, ← Nat.mul_assoc copies 40,
    Nat.mul_comm copies 80, Nat.mul_comm copies 40] at g
  rw [Nat.add_mul,Nat.add_mul]
  omega

end DCH.Unified.Merger.MergerCharges
