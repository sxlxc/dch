module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Data.Finmap
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Cslib.Foundations.Semantics.LTS.Execution

/-! Jacob and Brodal, Dynamic Planar Convex Hull, Theorem 1.
One finite program maintains a set of planar points from the empty state
for every legal history and every choice of fresh allocation addresses.
For pre-operation size n, peak space is O(1+n), queries take O(log(n+2))
worst-case time and updates take O(log(n+2)) amortized time even with queries
between them. Exact real arithmetic costs one step. See Palomar.Spec. -/

@[expose] public section
noncomputable section
namespace DCH
/-- Cartesian coordinates in the real plane. -/
abbrev Point := ℝ × ℝ
/-- Signed double area, positive for a counterclockwise turn. -/
def turn (q a x : Point) : ℝ :=
  (a.1 - q.1) * (x.2 - q.2) - (a.2 - q.2) * (x.1 - q.1)
/-- Linear functional in direction d. -/
def dot (d p : Point) : ℝ := d.1 * p.1 + d.2 * p.2
/-- Endpoints of a supporting segment, possibly equal. -/
structure Face where
  a : Point
  b : Point
/-- The full intersection of the hull with the directed supporting line.
Orientation fixes which side of the ray contains the hull. -/
def Contact (K : Set Point) (origin through : Point) (ccw : Bool) (f : Face) : Prop :=
  origin ≠ through ∧ through ∈ segment ℝ f.a f.b ∧
  (∀ x ∈ K, if ccw then 0 ≤ turn origin through x else turn origin through x ≤ 0) ∧
  K ∩ {x | turn origin through x = 0} = segment ℝ f.a f.b
/-- The other ends of the incident edges, in outgoing, incoming order for
counterclockwise traversal of a polygon. -/
inductive Neighbors
  | isolated | endpoint (other : Point) | polygon (next prev : Point)
/-- The incident vertices for a singleton, segment or polygon. -/
def IncidentNeighbors (K : Set Point) (q : Point) : Neighbors → Prop
  | .isolated => K = {q}
  | .endpoint r => q ≠ r ∧ K = segment ℝ q r
  | .polygon a b => turn q a b > 0 ∧
      Contact K q a true ⟨q, a⟩ ∧ Contact K q b false ⟨q, b⟩
/-- Two updates and three geometric queries. -/
inductive HullOp
  | insert (p : Point) | delete (p : Point)
  | extreme (direction : Point)
  | tangent (q : Point) | neighbor (q : Point)
/-- Observable results, including empty and boundary cases. -/
inductive Answer
  | done | empty
  | extreme (p : Point)
  | outside (left right : Face)
  | interior
  | edge (face : Face)
  | vertex (incident : Neighbors)
/-- Updates change membership. On a nonempty hull, neighbor queries require a vertex. -/
def HullOp.legal (op : HullOp) (S : Finset Point) : Prop :=
  match op with
  | .insert p => p ∉ S
  | .delete p => p ∈ S
  | .extreme _ => True
  | .tangent _ => True
  | .neighbor q => S = ∅ ∨ q ∈ (convexHull ℝ (↑S : Set Point)).extremePoints ℝ
/-- Abstract set after the operation. Queries preserve membership. -/
def HullOp.apply (op : HullOp) (S : Finset Point) : Finset Point :=
  match op with
  | .insert p => Insert.insert p S
  | .delete p => S.erase p
  | _ => S
/-- Answer relation before the operation. The two contacts may coincide for a
singleton or when an exterior query lies on the affine hull of a segment. -/
def ValidAnswer (S : Finset Point) (op : HullOp) (ans : Answer) : Prop :=
  let K := convexHull ℝ (↑S : Set Point)
  match op, ans with
  | .insert _, .done | .delete _, .done => True
  | .extreme _, .empty | .neighbor _, .empty | .tangent _, .empty => S = ∅
  | .extreme d, .extreme p => p ∈ S ∧ ∀ a ∈ S, dot d a ≤ dot d p
  | .tangent q, .outside l r =>
    q ∉ K ∧ Contact K q l.a true l ∧ Contact K q r.a false r
  | .tangent q, .interior => q ∈ interior K
  | .tangent q, .edge f => f.a ≠ f.b ∧ q ∈ openSegment ℝ f.a f.b ∧
      (Contact K f.a f.b true f ∨ Contact K f.a f.b false f)
  | .tangent q, .vertex ns | .neighbor q, .vertex ns => IncidentNeighbors K q ns
  | _, _ => False

namespace PointerMachine
/-- A register or field stores nil, a scalar or a pointer. -/
inductive Word
  | nil | scalar (value : ℝ) | ptr (address : ℕ)
  deriving DecidableEq
/-- Unit-cost scalar operations. -/
inductive Arithmetic
  | add | sub | mul
/-- Exact interpretation over the reals. -/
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
/-- Finite program with bounded registers and fixed record width. -/
structure PointerMachine where
  registers : ℕ
  fields : ℕ
  labels : ℕ
  code : Fin labels → PointerMachine.Instruction (Fin registers) (Fin fields) (Fin labels)

namespace PointerMachine
/-- A heap cell holds one word per field. -/
abbrev Record (M : PointerMachine) := Fin M.fields → Word
/-- Program counter, registers and live heap. -/
structure State (M : PointerMachine) where
  pc : Fin M.labels
  reg : Fin M.registers → Word
  heap : Finmap (fun _ : ℕ => Record M)
/-- Execute one instruction given an address for allocation. The caller
of this definition constrains it to be outside the current heap. -/
noncomputable def stepAt (M : PointerMachine) (a : ℕ) (s : State M) : Option (State M) :=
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
    some {pc := k, reg := setReg dst (.ptr a),
          heap := s.heap.insert a (fun _ => .nil)}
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

/-- All choices lead to a successful return within the specified bounds.
An invalid instruction cannot supply the required successor. -/
def Must (M : PointerMachine) (post : M.State → Prop) (peak : ℕ) : ℕ → M.State → Prop
  | 0, s => s.heap.keys.card ≤ peak ∧ M.code s.pc = .halt ∧ post s
  | n+1, s => s.heap.keys.card ≤ peak ∧ ((M.code s.pc = .halt ∧ post s) ∨
      ∀ a, a ∉ s.heap.keys → ∃ t, M.stepAt a s = some t ∧ Must M post peak n t)

/-- Each allocation may select any address outside the current live heap.
The address argument has no effect on other instructions. -/
def opaqueTransitions (M : PointerMachine) : Cslib.LTS M.State (Fin M.labels) :=
  ⟨fun s pc t => pc = s.pc ∧ ∃ a, a ∉ s.heap.keys ∧ M.stepAt a s = some t⟩

/-- A concrete terminating execution for one sequence of allocation choices. -/
structure OpaqueCall (M : PointerMachine) (initial final : M.State) where
  instructions : List (Fin M.labels)
  states : List M.State
  exec : M.opaqueTransitions.Execution initial instructions final states
  halted : M.code final.pc = .halt

def OpaqueCall.time {M : PointerMachine} {initial final : M.State}
    (call : M.OpaqueCall initial final) := call.instructions.length

def OpaqueCall.space {M : PointerMachine} {initial final : M.State}
    (call : M.OpaqueCall initial final) :=
  call.states.foldl (fun peak s => max peak s.heap.keys.card) 0

end PointerMachine
/-- A transition of a public operation records its verified number of primitive steps
in the second label component. The state list includes the initial and final states. -/
abbrev CostedTrace {State Op : Type*} (calls : Cslib.LTS State (Op × ℕ)) :=
  calls.Execution
/-- Positive logarithmic allowance, including at size zero. -/
def logBudget (n : ℕ) := 1 + Nat.clog 2 (n+1)
/-- Sum of budgets evaluated in the respective pre-states. -/
def traceBudget {State Op : Type*} (budget : State → Op → ℕ) :
    List State → List (Op × ℕ) → ℕ
  | s :: ss, (op, _) :: ops => budget s op + traceBudget budget ss ops
  | _, _ => 0
/-- Total actual cost recorded by the labels. -/
def traceTime {Op : Type*} (ops : List (Op × ℕ)) : ℕ := (ops.map Prod.snd).sum
/-- Uniform trace bound starting from the distinguished empty representation. -/
def AmortizedBound {State Op : Type*} (calls : Cslib.LTS State (Op × ℕ))
    (initial : State) (budget : State → Op → ℕ) : Prop :=
  ∃ startup factor : ℕ, ∀ labels t states, CostedTrace calls initial labels t states →
    traceTime labels ≤ startup + factor * traceBudget budget states labels

open PointerMachine
/-- Program with a fixed entry point and nine distinct interface registers. -/
structure HullProgram where
  machine : PointerMachine
  entry : Fin machine.labels
  /-- Register 0 contains the operation/result tag. The other eight registers
  carry up to four points. A program can keep additional private registers. -/
  port : Fin 9 ↪ Fin machine.registers

namespace HullProgram
/-- Initial state with no records and all registers nil. -/
def empty (P : HullProgram) : P.machine.State := ⟨P.entry, fun _ => .nil, ∅⟩
/-- Result tag and ordered list of output points. -/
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
end HullProgram
open HullProgram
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

set_option warningAsError false in
/-- One program and one invariant suffice for every legal history and every
sequence of fresh addresses, including arbitrary reuse after release. -/
theorem Palomar.fullyDynamicHull : Palomar.ExistsWithBounds := by
  sorry
end DCH
