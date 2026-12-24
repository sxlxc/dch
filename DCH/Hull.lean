module

public import DCH.Queries
public import DCH.Machine

/-! The exact target of paper Theorem 1 expressed over finite programs.
A program's input and output are copied through a fixed number of scalar registers.
Ghost sets are used only by the specification. -/

@[expose] public section

namespace DCH

open PointerMachine

structure HullProgram where
  machine : PointerMachine
  entry : Fin machine.labels
  /-- Register 0 contains the operation/result tag. The other eight registers
  carry up to four points. A program can keep additional private registers. -/
  port : Fin 9 ↪ Fin machine.registers

namespace HullProgram

def empty (P : HullProgram) : P.machine.State := ⟨P.entry, fun _ => .nil, ∅⟩

def input (op : HullOp) : ℕ × Point :=
  match op with
  | .insert p => (0,p)
  | .delete p => (1,p)
  | .extreme p => (2,p)
  | .tangent p => (3,p)
  | .neighbor p => (4,p)

/-- The caller supplies only the operation tag and one point. Output ports
3 through 8 retain their previous machine values, initially nil. -/
noncomputable def start (P : HullProgram) (s : P.machine.State) (op : HullOp) : P.machine.State :=
  let (code, p) := input op
  let reg := Function.update s.reg (P.port 0) (.scalar code)
  let reg := Function.update reg (P.port 1) (.scalar p.1)
  {s with pc := P.entry, reg := Function.update reg (P.port 2) (.scalar p.2)}

def answerFields : Answer → ℕ × List Point
  | .done => (0, [])
  | .empty => (1, [])
  | .extreme p => (2, [p])
  | .outside l r => (3, [l.a, l.b, r.a, r.b])
  | .interior => (4, [])
  | .edge f => (5, [f.a, f.b])
  | .vertex .isolated => (6, [])
  | .vertex (.endpoint p) => (7, [p])
  | .vertex (.polygon a b) => (8, [a,b])

theorem answerFields_length (a : Answer) : (answerFields a).2.length ≤ 4 := by
  cases a with
  | vertex n => cases n <;> simp [answerFields]
  | _ => simp [answerFields]

def returns (P : HullProgram) (s : P.machine.State) (a : Answer) : Prop :=
  s.reg (P.port 0) = .scalar (answerFields a).1 ∧
    ∀ i (h : i < (answerFields a).2.length),
      let p := (answerFields a).2[i]
      have hi : i < 4 := lt_of_lt_of_le h (answerFields_length a)
      s.reg (P.port ⟨2*i+1, by omega⟩) = .scalar p.1 ∧
        s.reg (P.port ⟨2*i+2, by omega⟩) = .scalar p.2

/-- Transitions use the real instruction count even if a program returns an erroneous
answer. The correctness predicate below separately requires legal operations to
return successfully and preserve the representation. -/
def operations (P : HullProgram) : Cslib.LTS (P.machine.State × Finset Point) (HullOp × ℕ) :=
  ⟨fun (s,S) (op,cost) (t,T) =>
    op.legal S ∧ T = op.apply S ∧ ∃ call : P.machine.Call (P.start s op) t, cost = call.time⟩

def IsQuery : HullOp → Prop
  | .insert _ | .delete _ => False
  | _ => True

/-- Use the same selection for the measured time and the allowed budget.
Query transitions stay in the trace, but contribute zero to both sums. -/
def updateCharge (op : HullOp) (n : ℕ) : ℕ :=
  match op with
  | .insert _ | .delete _ => n
  | _ => 0

def updateTime (labels : List (HullOp × ℕ)) : ℕ :=
  (labels.map fun (op, time) => updateCharge op time).sum

/-- Correctness, uniform space (including mid-call), totality, per-query time
and trace amortization, with size measured immediately before the operation. -/
structure Spec (P : HullProgram) (rep : P.machine.State → Finset Point → Prop)
    (C : ℕ) : Prop where
  init : rep P.empty ∅
  total : ∀ s S (op : HullOp), rep s S → op.legal S → ∃ t, Nonempty (P.machine.Call (P.start s op) t)
  correct : ∀ s S (op : HullOp) t, rep s S → op.legal S → ∀ call : P.machine.Call (P.start s op) t,
    rep t (op.apply S) ∧ (∃ a, P.returns t a ∧ ValidAnswer S op a) ∧
      call.space ≤ C * (1 + S.card) ∧ (IsQuery op → call.time ≤ C * logBudget S.card)
  amortized : AmortizedBound P.operations (P.empty, ∅) (fun s _ => logBudget s.2.card)
  /-- Updates must pay for themselves even when interleaved with queries. -/
  amortizedUpdates : ∃ startup factor : ℕ, ∀ labels t states,
    CostedTrace P.operations (P.empty, ∅) labels t states →
      updateTime labels ≤ startup + factor *
        traceBudget (fun s op => updateCharge op (logBudget s.2.card)) states labels

/-- Proposition to be inhabited by the dynamic hull construction. -/
def ExistsWithBounds : Prop := ∃ (P : HullProgram) (rep : P.machine.State → Finset Point → Prop) (C : ℕ), P.Spec rep C

end HullProgram
end DCH
