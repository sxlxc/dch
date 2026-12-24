module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-! Algebraic computation trees of Ben-Or (STOC 1983), Section 2. The register
index type records precisely the inputs and results of arithmetic ancestors. -/

@[expose] public section

namespace DCH

namespace AlgebraicTree

inductive Arithmetic where
  | add | sub | mul | div

/-- Ben-Or allows a real constant as the left operand of a binary instruction. -/
inductive Operand (ι : Type) where
  | reg (i : ι)
  | const (a : ℝ)

def Operand.read {ι : Type} (x : ι → ℝ) : Operand ι → ℝ
  | .reg i => x i
  | .const a => a

inductive Instruction (ι : Type) where
  | binary (op : Arithmetic) (left : Operand ι) (right : ι)
  | sqrt (i : ι)

/-- Undefined division and square root have no successor value. -/
noncomputable def Instruction.eval {ι : Type} (x : ι → ℝ) : Instruction ι → Option ℝ
  | .binary .add a j => some (a.read x + x j)
  | .binary .sub a j => some (a.read x - x j)
  | .binary .mul a j => some (a.read x * x j)
  | .binary .div a j => if x j = 0 then none else some (a.read x / x j)
  | .sqrt i => if 0 ≤ x i then some (Real.sqrt (x i)) else none

inductive Test where
  | positive | nonnegative | zero

noncomputable def Test.eval : Test → ℝ → Bool
  | .positive, a => decide (0 < a)
  | .nonnegative, a => decide (0 ≤ a)
  | .zero, a => decide (a = 0)

end AlgebraicTree

/-- Binary tests have two children. An arithmetic instruction introduces exactly
one new real register (indexed by none); all ancestors remain addressable. -/
inductive AlgebraicTree : Type → Type 1 where
  | leaf {ι} (answer : Bool) : AlgebraicTree ι
  | compute {ι} (instruction : AlgebraicTree.Instruction ι)
      (next : AlgebraicTree (Option ι)) : AlgebraicTree ι
  | branch {ι} (test : AlgebraicTree.Test) (reg : ι)
      (yes no : AlgebraicTree ι) : AlgebraicTree ι

namespace AlgebraicTree

def extend {ι : Type} (x : ι → ℝ) (newValue : ℝ) : Option ι → ℝ
  | none => newValue
  | some i => x i

/-- Answer and actual number of visited vertices, counting the output leaf. -/
noncomputable def run {ι : Type} : AlgebraicTree ι → (ι → ℝ) → Option (Bool × ℕ)
  | .leaf b, _ => some (b,1)
  | .compute op t, x => do
    let v ← op.eval x
    let (b,n) ← t.run (extend x v)
    return (b,n+1)
  | .branch p i l r, x => do
    let result := if p.eval (x i) then l.run x else r.run x
    let (b,n) ← result
    return (b,n+1)

def depth {ι : Type} : AlgebraicTree ι → ℕ
  | .leaf _ => 1
  | .compute _ t => t.depth + 1
  | .branch _ _ l r => max l.depth r.depth + 1

theorem run_cost_le_depth {ι : Type} (t : AlgebraicTree ι) (x : ι → ℝ)
    {b : Bool} {cost : ℕ} (h : t.run x = some (b,cost)) : cost ≤ t.depth := by
  induction t generalizing cost b with
  | leaf =>
    simp [run, depth] at h ⊢
    omega
  | compute op next ih =>
    cases hop : op.eval x with
    | none => simp [run, hop] at h
    | some v =>
      cases hs : next.run (extend x v) with
      | none => simp [run, hop, hs] at h
      | some result =>
        rcases result with ⟨br, c⟩
        have := ih _ hs
        simp [run, hop, hs, depth] at h ⊢
        omega
  | branch p i l r ihl ihr =>
    cases ht : p.eval (x i) with
    | false =>
      cases hs : r.run x with
      | none => simp [run, ht, hs] at h
      | some result =>
        rcases result with ⟨br,c⟩
        have := ihr _ hs
        simp [run, ht, hs, depth] at h ⊢
        omega
    | true =>
      cases hs : l.run x with
      | none => simp [run, ht, hs] at h
      | some result =>
        rcases result with ⟨br,c⟩
        have := ihl _ hs
        simp [run, ht, hs, depth] at h ⊢
        omega

/-- Every input reaches a valid answer within the given number of vertices. -/
def DecidesWithin {ι : Type} (t : AlgebraicTree ι) (W : Set (ι → ℝ)) (h : ℕ) : Prop :=
  ∀ x, ∃ b c, t.run x = some (b,c) ∧ c ≤ h ∧ (b = true ↔ x ∈ W)

end AlgebraicTree
end DCH
