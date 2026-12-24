module

public import Cslib.Foundations.Semantics.LTS.Execution
public import Mathlib.Data.Finmap
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log

/-! The bounded-record pointer machine of §2.2 and finite trace accounting. -/

@[expose] public section

noncomputable section

namespace DCH

namespace PointerMachine

inductive Word
  | nil
  | scalar (value : ℝ)
  | ptr (address : ℕ)
  deriving DecidableEq

inductive Arithmetic
  | add | sub | mul

def Arithmetic.eval : Arithmetic → ℝ → ℝ → ℝ
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)

/-- All operands and jump targets are fixed fields of the program text. A scalar can
never become an address. Geometric predicates may operate on homogeneous coordinates. -/
inductive Instruction (Reg Field Label : Type)
  | halt
  | clear (dst : Reg) (next : Label)
  | constant (value : ℝ) (dst : Reg) (next : Label)
  | copy (src dst : Reg) (next : Label)
  | arithmetic (op : Arithmetic) (x y dst : Reg) (next : Label)
  | equal (x y : Reg) (yes no : Label)
  | less (x y : Reg) (yes no : Label)
  | alloc (dst : Reg) (next : Label)
  | release (ptr : Reg) (next : Label)
  | read (ptr : Reg) (field : Field) (dst : Reg) (next : Label)
  | write (ptr : Reg) (field : Field) (src : Reg) (next : Label)

end PointerMachine

structure PointerMachine where
  registers : ℕ
  fields : ℕ
  labels : ℕ
  code : Fin labels → PointerMachine.Instruction (Fin registers) (Fin fields) (Fin labels)

namespace PointerMachine

abbrev Record (M : PointerMachine) := Fin M.fields → Word

structure State (M : PointerMachine) where
  pc : Fin M.labels
  reg : Fin M.registers → Word
  heap : Finmap (fun _ : ℕ => Record M)

/-- Addresses are abstract names. A deterministic allocator uses a fresh name above
all current names. The program can compare pointers only for equality. -/
def State.fresh (s : State M) : ℕ := s.heap.keys.sup Nat.succ

theorem fresh_not_mem (s : State M) : s.fresh ∉ s.heap.keys := by
  intro h
  have := Finset.le_sup (f := Nat.succ) h
  exact Nat.not_succ_le_self _ this

noncomputable def step (M : PointerMachine) (s : State M) : Option (State M) :=
  let setReg dst value := Function.update s.reg dst value
  match M.code s.pc with
  | .halt => none
  | .clear dst k => some {s with pc := k, reg := setReg dst .nil}
  | .constant v dst k => some {s with pc := k, reg := setReg dst (.scalar v)}
  | .copy src dst k => some {s with pc := k, reg := setReg dst (s.reg src)}
  | .arithmetic op x y dst k => do
    let .scalar a := s.reg x | none
    let .scalar b := s.reg y | none
    return {s with pc := k, reg := setReg dst (.scalar (op.eval a b))}
  | .equal x y yes no => some {s with pc := if s.reg x = s.reg y then yes else no}
  | .less x y yes no => do
    let .scalar a := s.reg x | none
    let .scalar b := s.reg y | none
    return {s with pc := if a < b then yes else no}
  | .alloc dst k =>
    some {pc := k, reg := setReg dst (.ptr s.fresh),
          heap := s.heap.insert s.fresh (fun _ => .nil)}
  | .release ptr k => do
    let .ptr a := s.reg ptr | none
    guard (a ∈ s.heap)
    return {s with pc := k, heap := s.heap.erase a}
  | .read ptr f dst k => do
    let .ptr a := s.reg ptr | none
    let record ← s.heap.lookup a
    return {s with pc := k, reg := setReg dst (record f)}
  | .write ptr f src k => do
    let .ptr a := s.reg ptr | none
    let record ← s.heap.lookup a
    return {s with pc := k, heap := s.heap.insert a (Function.update record f (s.reg src))}

/-- A label records the program counter of one executed instruction. -/
def transitions (M : PointerMachine) : Cslib.LTS M.State (Fin M.labels) :=
  ⟨fun s pc t => pc = s.pc ∧ M.step s = some t⟩

/-- A call terminates at a halt instruction. Stuck ill-typed states cannot return.
The witness records every intermediate state and hence every transient allocation. -/
structure Call (M : PointerMachine) (initial final : M.State) where
  instructions : List (Fin M.labels)
  states : List M.State
  exec : M.transitions.Execution initial instructions final states
  halted : M.code final.pc = .halt

def Call.time {M : PointerMachine} {initial final : M.State} (call : M.Call initial final) := call.instructions.length

def Call.space {M : PointerMachine} {initial final : M.State} (call : M.Call initial final) :=
  call.states.foldl (fun peak s => max peak s.heap.keys.card) 0

end PointerMachine

/-- A transition of a public operation records its verified number of primitive steps
in the second label component. The state list includes the initial and final states. -/
abbrev CostedTrace {State Op : Type*} (calls : Cslib.LTS State (Op × ℕ)) :=
  calls.Execution

def logBudget (n : ℕ) := 1 + Nat.clog 2 (n+1)

def traceBudget {State Op : Type*} (budget : State → Op → ℕ) :
    List State → List (Op × ℕ) → ℕ
  | s :: ss, (op, _) :: ops => budget s op + traceBudget budget ss ops
  | _, _ => 0

def traceTime {Op : Type*} (ops : List (Op × ℕ)) : ℕ := (ops.map Prod.snd).sum

/-- Uniform trace bound starting from the distinguished empty representation. -/
def AmortizedBound {State Op : Type*} (calls : Cslib.LTS State (Op × ℕ))
    (initial : State) (budget : State → Op → ℕ) : Prop :=
  ∃ startup factor : ℕ, ∀ labels t states, CostedTrace calls initial labels t states →
    traceTime labels ≤ startup + factor * traceBudget budget states labels

theorem potential_trace {State Op : Type*} {calls : Cslib.LTS State (Op × ℕ)}
    {budget : State → Op → ℕ} {Φ : State → ℕ} {C : ℕ}
    (localBound : ∀ s op time t, calls.Tr s (op, time) t →
      time + Φ t ≤ Φ s + C * budget s op)
    {s t labels states} (run : CostedTrace calls s labels t states) :
    traceTime labels + Φ t ≤ Φ s + C * traceBudget budget states labels := by
  induction run with
  | refl => simp [traceTime, traceBudget]
  | @stepL r s t label labels states hstep _ ih =>
    obtain ⟨op, time⟩ := label
    have := localBound r op time s hstep
    simp [traceTime, traceBudget, Nat.mul_add] at ih ⊢
    omega

theorem amortizedBound_of_potential {State Op : Type*} {calls : Cslib.LTS State (Op × ℕ)}
    (initial : State) {budget : State → Op → ℕ} {Φ : State → ℕ} {C : ℕ}
    (h : ∀ s op time t, calls.Tr s (op, time) t → time + Φ t ≤ Φ s + C * budget s op) :
    AmortizedBound calls initial budget := by
  refine ⟨Φ initial, C, fun _ _ _ run => ?_⟩
  exact (Nat.le_add_right _ _).trans (potential_trace h run)

end DCH
