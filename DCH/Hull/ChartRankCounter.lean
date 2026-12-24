module

public import DCH.Hull.ChartEpochHeaders
public import DCH.Kinetic.EpochCosts
import Mathlib.Tactic

/-! Count a threshold crossing by doubling or adding a stride. Both
loops use only comparisons, additions and fixed register positions. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

variable {j K : ℕ}

abbrev Mem := Store 12 6
abbrev Code := Routine 12 6
abbrev Text := Script 12 6

def advance (twice : Bool) : Text := ops [
  .assignment (.arithmetic .add 0 (if twice then 0 else 4) 0),
  .assignment (.arithmetic .add 1 3 1)]

def count (twice : Bool) : Code := .repeatWhile (.less 0 2) 3 ((advance twice).code 3)

def atStep (s : Mem) (f : ℕ → ℕ) (i : ℕ) : Mem :=
  (s.put 0 (.scalar (f i))).put 1 (.scalar i)

theorem count_runs (s : Mem) (f : ℕ → ℕ) (twice : Bool) (step limit n : ℕ)
    (one : s.reg 3=.scalar 1) (by_ : s.reg 4=.scalar step) (stop : s.reg 2=.scalar limit)
    (succ : ∀ i,f (i+1)=f i+(if twice then f i else step))
    (test : ∀ i,i<n ↔ f i<limit) :
    (count twice).Runs (atStep s f 0) (atStep s f n) (6*n+1) s.size := by
  suffices ∀ l i : ℕ,i+l=n → (count twice).Runs (atStep s f i) (atStep s f n) (6*l+1) s.size from
    this n 0 (Nat.zero_add _)
  intro l
  induction l with
  | zero =>
    intro i eq
    have done_ : (Comparison.less 0 2).target (atStep s f n)=some false := by
      have no : ¬f n<limit := mt (test _).mpr (lt_irrefl _)
      simp [Comparison.target,atStep,Store.put,stop,no]
    rw [show i=n from eq]
    exact Routine.while_done done_
  | succ l ih =>
    intro i eq
    have lt : f i<limit := (test i).mp (by omega)
    have go : (Comparison.less 0 2).target (atStep s f i)=some true := by
      simp [Comparison.target,atStep,Store.put,stop,lt]
    have ev : (advance twice).exec (atStep s f i)=some (atStep s f (i+1)) := by
      cases twice <;> simp_all only [Bool.false_eq_true,ite_true,ite_false] <;>
        simp [advance,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,
          atStep,Store.put,one,by_,succ,Function.update_comm (show (0:Fin 12)≠1 by decide)]
    have rest := ih (i+1) (by omega)
    have run := Routine.while_step go ((advance twice).sound 3 ev).1 rest
    exact run.mono (by change 4+2+(6*l+1)≤_;omega)
      (max_le (max_le le_rfl le_rfl) (max_le le_rfl le_rfl))

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
