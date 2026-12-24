module

public import DCH.IntervalTree.MixedBudget
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintenance.SecondaryCall
open Parametric Cslib.Algorithms.Lean
variable {H : Type} {D : ℕ→ℕ}

theorem run_append (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ)
    (s : Mutable H) (a b : List SecondaryCall) :
    let first := run hp point tag j s a
    let second := run hp point tag j first.ret b
    run hp point tag j s (a++b)=⟨second.ret,first.time+second.time⟩ := by
  induction a generalizing s with
  | nil => simp [run]
  | cons c a ih => simp only [List.cons_append,run,ih,Nat.add_assoc]

theorem failures_append (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ)
    (s : Mutable H) (a b : List SecondaryCall) :
    sumFails hp point tag j s (a++b)=sumFails hp point tag j s a+sumFails hp point tag j (run hp point tag j s a).ret b := by
  induction a generalizing s with
  | nil => simp [run,sumFails]
  | cons c a ih => simp only [List.cons_append,run,sumFails,ih,Nat.add_assoc]

theorem legal_append (hp : VerticalHeap H D) (point : ℕ→Point) (tag : Point→ℕ) (j : ℕ)
    (s : Mutable H) (a b : List SecondaryCall) :
    LegalTrace hp point tag j s (a++b) ↔ LegalTrace hp point tag j s a ∧ LegalTrace hp point tag j (run hp point tag j s a).ret b := by
  induction a generalizing s with
  | nil => simp [LegalTrace,run]
  | cons c a ih => simp only [List.cons_append,LegalTrace,run,ih,and_assoc]

end DCH.IntervalTree.Maintenance.SecondaryCall
