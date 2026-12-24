module

public import DCH.Splitter.ProbeLayout
import Mathlib.Tactic

/-! Prepare bisection by a stack of parity bits. Subtract two repeatedly to obtain a quotient and parity. Both children reuse the remaining stack, since child lengths at any depth differ by at most one. The sum of preparation costs is linear. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


/-- Scalar comparisons and increments suffice for division into pairs.
The last index is the number of operations, including the end tests. -/
inductive Pairs : ℕ → ℕ → Bool → ℕ → Prop
  | zero : Pairs 0 0 false 1
  | one : Pairs 1 0 true 2
  | next {n k t : ℕ} {odd : Bool} (rest : Pairs n k odd t) : Pairs (n+2) (k+1) odd (t+4)

theorem Pairs.size {n k t : ℕ} {odd : Bool} (count : Pairs n k odd t) :
    n=2*k+odd.toNat := by
  induction count with
  | zero | one => rfl
  | next => omega

theorem pair_up (n : ℕ) : ∃k odd t,Pairs n k odd t ∧ t≤2*n+1 := by
  match n with
  | 0 => exact ⟨_,_,_,.zero,le_rfl⟩
  | 1 => exact ⟨_,_,_,.one,by decide⟩
  | n+2 =>
    obtain ⟨k,odd,t,run,fee⟩ := pair_up n
    exact ⟨_,_,_,.next run,by omega⟩

/-- The list contains only parity flags. Four ticks on each level cover
the size test and creation and linking of one flag cell. -/
inductive Schedule : ℕ → List Bool → ℕ → Prop
  | done : Schedule 0 [] 1
  | step {n k t m : ℕ} {odd : Bool} {flags : List Bool} (pos : 0<n)
      (head : Pairs n k odd t) (tail : Schedule k flags m) :
      Schedule n (odd::flags) (4+t+m)

theorem schedule (n : ℕ) : ∃flags t,Schedule n flags t ∧ t≤14*n+1 := by
  by_cases pos : 0<n
  · obtain ⟨k,odd,t,head,one⟩ := pair_up n
    have eq := head.size
    have small : k<n := by omega
    obtain ⟨flags,m,tail,two⟩ := schedule k
    exact ⟨_,_,.step pos head tail,by omega⟩
  · obtain rfl : n=0 := by omega
    exact ⟨_,_,.done,le_rfl⟩
termination_by n

/-- Consume an ordered list of adjacent pairs once, threading its
remaining tail. Short selects the smaller of the two possible widths. -/
inductive Fill : List Bool → Bool → List (α × α) → Node α → List (α × α) → ℕ → Prop
  | empty {short src} : Fill [] short src .empty src 2
  | zero {src} : Fill [true] true src .empty src 2
  | branch {odd short : Bool} {flags : List Bool} {pair : α × α} {src mid rest}
      {left right : Node α} {i j : ℕ}
      (nonempty : odd=false ∨ short=false ∨ flags≠[])
      (before : Fill flags (short || !odd) src left (pair::mid) i)
      (after : Fill flags (short && !odd) mid right rest j) :
      Fill (odd::flags) short src (.turn pair left right) rest (i+j+16)

end DCH.OracleArray.ProbeTree
