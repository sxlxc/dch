module

public import DCH.Hull.ChartEpochPublish
import Mathlib.Tactic

/-! A clock for internal epoch boundaries. It counts insertions even
when some of those points have since been erased. The capacity is
initialized to the first boundary and doubles after each rebuild. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Boundary
open PointerMachine
open Merger.Physical.BridgeCode
open scoped Classical

variable {K n j : ℕ}

def Clock (v : Fin 2 → Word) (n j : ℕ) : Prop :=
  (n=0 ∧ j=256 ∧ v 0=.nil ∧ v 1=.nil) ∨
  (v 0=.scalar n ∧ v 1=.scalar (↑(2^(j+1) : ℕ)))

def advance (K : ℕ) : Script (9+(K+2)) 6 :=
  .seq (assign (.clear (port 0))) (.branch (.equal (counter 1) (port 0))
    (ops [.assignment (.constant 1 (counter 0)),
      .assignment (.constant (↑(2^257 : ℕ)) (counter 1))])
    (ops [.assignment (.constant 1 (port 0)),
      .assignment (.arithmetic .add (counter 0) (port 0) (counter 0))]))

def double (K : ℕ) : Assignment (9+(K+2)) :=
  .arithmetic .add (counter 1) (counter 1) (counter 1)

def full (K : ℕ) : Comparison (9+(K+2)) := .equal (counter 0) (counter 1)

set_option exponentiation.threshold 257 in
theorem advance_runs (s : Wide K) (old : Clock (counts s) n j) :
    ∃ u, ((advance K).code (port 0)).Runs s u 7 s.size ∧ u.heap=s.heap ∧
      retained (K:=K) (L:=2) u=retained s ∧ Clock (counts u) (n+1) j := by
  have diff : counter (K:=K) 1 ≠ counter 0 := by simp [counter]
  let put (v : Word) := (s.put (port 0) v).put (counter 0) (.scalar ↑(n+1))
  unfold counts at old
  rcases old with ⟨rfl,rfl,l,r⟩|⟨l,r⟩
  · let t := (put .nil).put (counter 1) (.scalar (↑(2^257 : ℕ)))
    have ok : (advance K).exec s=some t := by
      simp [advance,assign,ops,Script.exec,Comparison.target,Atom.exec,Assignment.eval,
        Store.put,Function.update_of_ne (Ne.symm (port_ne _ _)),r,t,put]
    refine ⟨_,((advance K).sound (port 0) ok).1,rfl,?_,.inr ?_⟩
    · funext i
      simp [retained,t,put,Store.put,Function.update_of_ne (keep_port _ _),
        Function.update_of_ne (keep_counter _ _)]
    · simp [counts,t,put,Store.put,Ne.symm diff]
  · have ok : (advance K).exec s=some (put (.scalar 1)) := by
      simp [advance,assign,ops,Script.exec,Comparison.target,Atom.exec,Assignment.eval,
        Arithmetic.eval,Store.put,Function.update_of_ne (Ne.symm (port_ne _ _)),l,r,put]
    refine ⟨_,((advance K).sound (port 0) ok).1,rfl,?_,.inr ?_⟩
    · funext i
      simp [retained,put,Store.put,Function.update_of_ne (keep_port _ _),
        Function.update_of_ne (keep_counter _ _)]
    · simp [counts,put,Store.put,Function.update_of_ne (Ne.symm (port_ne _ _)),
        Function.update_of_ne diff,r]

theorem test (s : Wide K) (now : Clock (counts s) (n+1) j) :
    (full K).target s=some (decide (n+1=2^(j+1))) := by
  unfold counts at now
  obtain ⟨l,r⟩ := now.resolve_left (by simp)
  simp only [full,Comparison.target,l,r,Word.scalar.injEq,Nat.cast_inj]

theorem double_runs (s : Wide K) (now : Clock (counts s) (n+1) j) :
    ∃ u, ((double K).routine 6).Runs s u 1 s.size ∧ u.heap=s.heap ∧
      retained (K:=K) (L:=2) u=retained s ∧ Clock (counts u) (n+1) (j+1) := by
  have diff : counter (K:=K) 0 ≠ counter 1 := by simp [counter]
  unfold counts at now
  obtain ⟨l,r⟩ := now.resolve_left (by simp)
  let t := s.put (counter 1) (.scalar (↑(2^(j+1+1) : ℕ)))
  have ok : (double K).eval s=some t := by
    simp [double,Assignment.eval,Arithmetic.eval,r,t,pow_succ (2:ℝ) (j+1),mul_two]
  refine ⟨_,Assignment.runs ok,rfl,?_,.inr ?_⟩
  · funext i
    simp [retained,t,Store.put,Function.update_of_ne (keep_counter _ _)]
  · simp [counts,t,Store.put,diff,l]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Boundary
