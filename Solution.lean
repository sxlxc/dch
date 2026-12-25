module

public import DCH.Hull.Main

/-! The same interface as Challenge. Explicit case analysis keeps the statement
independent of the pattern matchers Lean shares within each source module. -/

@[expose] public section
noncomputable section
namespace DCH
open PointerMachine HullProgram

namespace Palomar
/-- Operation tag and two real coordinates. -/
def input (op : HullOp) : ℕ × Point :=
  op.casesOn (fun p => (0,p)) (fun p => (1,p)) (fun p => (2,p))
    (fun p => (3,p)) (fun p => (4,p))
/-- The caller supplies only the operation tag and one point. Output ports
3 through 8 retain their previous machine values, initially nil. -/
noncomputable def start (P : HullProgram) (s : P.machine.State) (op : HullOp) : P.machine.State :=
  let (code, p) := input op
  let reg := Function.update s.reg (P.port 0) (.scalar code)
  let reg := Function.update reg (P.port 1) (.scalar p.1)
  {s with pc := P.entry, reg := Function.update reg (P.port 2) (.scalar p.2)}
/-- Each of the four output points fits in a pair of the eight coordinate ports. -/
theorem port_bound {i j : ℕ} (hi : i < 4) (hj : j ≤ 2) : 2*i+j < 9 :=
  Nat.lt_succ_of_le (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.le_of_lt_succ hi)) hj)
/-- The output registers encode this answer, ignoring unused registers. -/
def returns (P : HullProgram) (s : P.machine.State) (a : Answer) : Prop :=
  s.reg (P.port 0) = .scalar (answerFields a).1 ∧
    ∀ i (h : i < (answerFields a).2.length),
      let p := (answerFields a).2[i]
      have hi : i < 4 := lt_of_lt_of_le h (answerFields_length a)
      s.reg (P.port ⟨2*i+1, port_bound hi (by decide)⟩) = .scalar p.1 ∧
        s.reg (P.port ⟨2*i+2, port_bound hi (by decide)⟩) = .scalar p.2
/-- Transitions use the real instruction count even if a program returns an erroneous
answer. The correctness predicate below separately requires legal operations to
return successfully and preserve the representation. -/
def operations (P : HullProgram) : Cslib.LTS (P.machine.State × Finset Point) (HullOp × ℕ) :=
  ⟨fun (s,S) (op,cost) (t,T) =>
    op.legal S ∧ T = op.apply S ∧ ∃ call : P.machine.OpaqueCall (start P s op) t, cost = call.time⟩
/-- Operations subject to the worst-case bound. -/
def IsQuery (op : HullOp) : Prop :=
  op.casesOn (fun _ => False) (fun _ => False) (fun _ => True) (fun _ => True) (fun _ => True)
/-- Queries contribute zero to both the measured time and the update budget. -/
def updateCharge (op : HullOp) (n : ℕ) : ℕ :=
  op.casesOn (fun _ => n) (fun _ => n) (fun _ => 0) (fun _ => 0) (fun _ => 0)
/-- Total actual time spent on insertions and deletions. -/
def updateTime (labels : List (HullOp × ℕ)) : ℕ :=
  (labels.map fun (op, time) => updateCharge op time).sum
/-- All fresh choices must lead to a halt. Every resulting call must satisfy
correctness, peak space, and per-query time, and every mixed trace must
satisfy both amortized bounds. Sizes are measured before the operation. -/
structure Spec (P : HullProgram) (rep : P.machine.State → Finset Point → Prop)
    (C : ℕ) : Prop where
  init : rep P.empty ∅
  total : ∀ s S (op : HullOp), rep s S → op.legal S →
    ∃ time, P.machine.Must (fun _ => True) (C * (1 + S.card)) time (start P s op)
  correct : ∀ s S (op : HullOp) t, rep s S → op.legal S → ∀ call : P.machine.OpaqueCall (start P s op) t,
    rep t (op.apply S) ∧ (∃ a, returns P t a ∧ ValidAnswer S op a) ∧
      call.space ≤ C * (1 + S.card) ∧ (IsQuery op → call.time ≤ C * logBudget S.card)
  amortized : AmortizedBound (operations P) (P.empty, ∅) (fun s _ => logBudget s.2.card)
  /-- Updates must pay for themselves even when interleaved with queries. -/
  amortizedUpdates : ∃ startup factor : ℕ, ∀ labels t states,
    CostedTrace (operations P) (P.empty, ∅) labels t states →
      updateTime labels ≤ startup + factor *
        traceBudget (fun s op => updateCharge op (logBudget s.2.card)) states labels
/-- Proposition to be inhabited by the dynamic hull construction. -/
def ExistsWithBounds : Prop := ∃ (P : HullProgram) (rep : P.machine.State → Finset Point → Prop) (C : ℕ), Spec P rep C
end Palomar


theorem Palomar.fullyDynamicHull : Palomar.ExistsWithBounds := by
  obtain ⟨P, rep, C, h⟩ := DCH.fullyDynamicHull
  have query : Palomar.IsQuery = HullProgram.IsQuery := by funext op; cases op <;> rfl
  have charge : Palomar.updateCharge = HullProgram.updateCharge := by funext op n; cases op <;> rfl
  have start_eq : Palomar.start P = P.start := by
    funext s op
    cases op <;> rfl
  have ops : Palomar.operations P = P.opaqueOperations := by
    unfold Palomar.operations
    rw [start_eq]
    rfl
  refine ⟨P, rep, C, h.init, ?_, ?_, ?_, ?_⟩
  · rw [start_eq]
    exact h.total
  · rw [query, start_eq]
    exact h.correct
  · rw [ops]
    exact h.amortized
  · rw [ops]
    unfold Palomar.updateTime
    rw [charge]
    exact h.amortizedUpdates

end DCH
