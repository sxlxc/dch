module

public import DCH.Lower.RealRAM
public import Mathlib.Data.Finset.Basic

/-! Returning from a RAM subroutine preserves the final real registers and
discrete control for the next data-structure call. -/

@[expose] public section

namespace DCH.RealRAM

abbrev Registers := ℕ → ℝ
abbrev Config (C : Type) := C × Registers

/-- A successful one-instruction step. A leaf returns its bit; all other
instructions either produce a successor configuration or are undefined. -/
noncomputable def step {C : Type} (p : Program C) (s : Config C) :
    Option (Bool ⊕ Config C) :=
  match p s.1 with
  | .halt b => some (.inl b)
  | .advance next => some (.inr (next, s.2))
  | .copy i j next => some (.inr (next, Function.update s.2 j (s.2 i)))
  | .compute op j next =>
    (op.eval s.2).map (fun v => .inr (next, Function.update s.2 j v))
  | .branch test i yes no => some (.inr (if test.eval (s.2 i) then yes else no, s.2))

/-- An exact-cost completed call. All steps are deterministic and the
halt instruction itself consumes one unit, as in the tree model. -/
inductive Call {C : Type} (p : Program C) : Config C → Bool → Config C → ℕ → Prop where
  | halt {s b} (h : p s.1 = .halt b) : Call p s b s 1
  | next {s t u b c} (h : step p s = some (.inr t)) (rest : Call p t b u c) :
      Call p s b u (c+1)

theorem Call.cost_pos {C : Type} {p : Program C} {s t b c} (call : Call p s b t c) :
    0 < c := by cases call <;> omega

theorem run_step {C : Type} (p : Program C) {s t : Config C}
    (h : step p s = some (.inr t)) (fuel : ℕ) :
    run p (fuel+1) s.1 s.2 = run p fuel t.1 t.2 := by
  cases hc : p s.1 with
  | halt b => simp [step,hc] at h
  | advance next => simp [step,hc] at h; subst t; simp [run,hc]
  | copy i j next => simp [step,hc] at h; subst t; simp [run,hc]
  | compute op j next =>
    cases hv : op.eval s.2 with
    | none => simp [step,hc,hv] at h
    | some v => simp [step,hc,hv] at h; subst t; simp [run,hc,hv]
  | branch test i yes no => simp [step,hc] at h; subst t; simp [run,hc]

theorem Call.run_of_le {C : Type} {p : Program C} {s t b c} (call : Call p s b t c)
    {fuel : ℕ} (hc : c ≤ fuel) : run p fuel s.1 s.2 = some b := by
  induction call generalizing fuel with
  | halt h =>
    cases fuel with
    | zero => omega
    | succ fuel => simp [run,h]
  | next h _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [run_step _ h]
      exact ih (by omega)

end DCH.RealRAM

namespace DCH.Lower

open RealRAM

inductive MembershipOp where
  | insert (a : ℝ)
  | member (a : ℝ)

/-- The key register and the two entry points of a real-RAM implementation. -/
structure MembershipProgram (C : Type) where
  code : Program C
  initial : C
  insertEntry : C → C
  memberEntry : C → C
  argument : ℕ

namespace MembershipOp

def key : MembershipOp → ℝ
  | .insert a | .member a => a

def isQuery : MembershipOp → Bool
  | .insert _ => false
  | .member _ => true

noncomputable def apply (op : MembershipOp) (S : Finset ℝ) : Finset ℝ :=
  match op with
  | .insert a => Insert.insert a S
  | .member _ => S

def nextTime (op : MembershipOp) (last : Option ℝ) : Option ℝ :=
  match op with
  | .insert _ => last
  | .member a => some a

def legal (op : MembershipOp) (kinetic : Bool) (last : Option ℝ) : Prop :=
  match op, last with
  | .member a, some t => kinetic = true → t ≤ a
  | _, _ => True

def correct (op : MembershipOp) (S : Finset ℝ) (b : Bool) : Prop :=
  match op with
  | .insert _ => True
  | .member a => b = true ↔ a ∈ S

end MembershipOp

namespace MembershipProgram

def empty {C : Type} (P : MembershipProgram C) : Config C := (P.initial, fun _ => 0)

def start {C : Type} (P : MembershipProgram C) (s : Config C) (op : MembershipOp) : Config C :=
  (if op.isQuery then P.memberEntry s.1 else P.insertEntry s.1,
   Function.update s.2 P.argument op.key)

end MembershipProgram

/-- Semantic part of Definition 29. The representation accounts for the last
time in a kinetic trace. A repeated insertion still executes a real call. -/
structure MembershipSpec {C : Type} (P : MembershipProgram C) (kinetic : Bool)
    (rep : Config C → Finset ℝ → Option ℝ → Prop) : Prop where
  empty : rep P.empty ∅ none
  total : ∀ s S t op, rep s S t → MembershipOp.legal op kinetic t →
    ∃ answer final cost, Call P.code (P.start s op) answer final cost
  correct : ∀ s S t op, rep s S t → MembershipOp.legal op kinetic t →
    ∀ b final c, Call P.code (P.start s op) b final c →
      op.correct S b ∧ rep final (op.apply S) (op.nextTime t)

/-- The batch budget in Section 11 charges both preprocessing and the later
queries. This supports amortization when preprocessing leaves positive credit. -/
inductive MembershipBatch {C : Type} (P : MembershipProgram C) :
    Config C → List MembershipOp → List Bool → Config C → ℕ → Prop where
  | nil (s) : MembershipBatch P s [] [] s 0
  | cons {s u t op ops b bs c d} (first : Call P.code (P.start s op) b u c)
      (rest : MembershipBatch P u ops bs t d) :
      MembershipBatch P s (op::ops) (b::bs) t (c+d)

def MembershipBatchBudget {C : Type} (P : MembershipProgram C) (kinetic : Bool)
    (I q : ℕ → ℝ) : Prop :=
  ∃ factor : ℝ, 1 ≤ factor ∧ ∀ (xs ys : List ℝ), (kinetic = true → ys.Pairwise (· ≤ ·)) →
    ∀ bs s c, MembershipBatch P P.empty (xs.map .insert ++ ys.map .member) bs s c →
      c ≤ factor * (xs.length * I xs.length + ys.length * q xs.length)

end DCH.Lower
