module

public import DCH.Unified.Bootstrap.Functor.Init
import Mathlib.Tactic

/-! Native 12-field specialization of the counter, degree and stride
loops from ChartRankCounter, ChartRankDegree and ChartRankStride. Running
directly on the sixteen cabinet registers avoids allocating a guard row. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor.Counter
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {j : ℕ}

abbrev Mem := Store 16 12
abbrev Code := Routine 16 12
abbrev Text := Script 16 12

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
          atStep,Store.put,one,by_,succ,Function.update_comm (show (0:Fin 16)≠1 by decide)]
    have rest := ih (i+1) (by omega)
    have run := Routine.while_step go ((advance twice).sound 3 ev).1 rest
    exact run.mono (by change 4+2+(6*l+1)≤_;omega)
      (max_le (max_le le_rfl le_rfl) (max_le le_rfl le_rfl))

def sizes (i : ℕ) := 16*2^i

theorem sizes_lt (big : 256≤j) (i : ℕ) :
    i<degreeLog j ↔ sizes i<j+1 := by
  have nz : j≠0 := by omega
  rw [sizes,show 16=2^4 by rfl,←pow_add,Nat.lt_succ_iff,←Nat.le_log_iff_pow_le (by decide) nz]
  unfold degreeLog
  omega

def base (s : Mem) (j : ℕ) :=
  (((s.put 3 (.scalar 1)).put 4 (.scalar 0)).put 2 (.scalar ((j:ℝ)+1))).put 6 (.scalar (1/16))

def start : Text := ops [.assignment (.constant 1 3),.assignment (.constant 0 4),
  .assignment (.arithmetic .add 5 3 2),.assignment (.constant (1/16) 6),
  .assignment (.constant 16 0),.assignment (.constant 0 1)]

def logarithm : Code := .seq 0 (start.code 0) (count true)

def first (s : Mem) (j : ℕ) := atStep (base s j) sizes (degreeLog j)

theorem log_runs (s : Mem) (reg : s.reg 5=.scalar j) (big : 256≤j) :
    logarithm.Runs s (first s j) (14+6*degreeLog j) s.size := by
  have ev : start.exec s=some (atStep (base s j) sizes 0) := by
    simp [start,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,
      reg,Store.put,base,atStep,sizes]
  have stop : (base s j).reg 2=.scalar (j+1 : ℕ) := by simp [base,Store.put]
  have succ (i) : sizes (i+1)=sizes i+(if true then sizes i else 0) := by
    simp [sizes,pow_succ];ring
  have run := count_runs (base s j) sizes true 0 (j+1) (degreeLog j)
    rfl (by simp [base,Store.put]) stop succ (sizes_lt big)
  exact (Routine.seq_runs 0 (start.sound 0 ev).1 run).mono
    (by change 12+1+(6*degreeLog j+1)≤_;omega) (max_le le_rfl le_rfl)

def steps (j i : ℕ) := (i+1)*degreeLog j

theorem steps_lt (big : 256≤j) (i : ℕ) :
    i<(j+1)/degreeLog j ↔ steps j i<j+2 := by
  have pos : 0<degreeLog j := (epoch_scales big).1
  exact (Nat.le_div_iff_mul_le pos).trans Nat.lt_succ_iff.symm

def stride : Text := ops [.assignment (.copy 1 4),.assignment (.arithmetic .mul 0 6 6),
  .assignment (.arithmetic .add 2 3 2),.assignment (.copy 4 0),.assignment (.constant 0 1)]

def setup (s : Mem) (j : ℕ) :=
  ((s.put 4 (.scalar (degreeLog j))).put 6 (.scalar (degree j))).put 2 (.scalar (j+2 : ℕ))

def quotient : Code := .seq 0 (stride.code 0) (count false)

def second (s : Mem) (j : ℕ) :=
  atStep (setup (first s j) j) (steps j) ((j+1)/degreeLog j)

theorem scale (j : ℕ) : (sizes (degreeLog j):ℝ)*(1/16)=(degree j:ℝ) := by
  simp [sizes,degree]
  ring

theorem quotient_runs (s : Mem) (big : 256≤j) :
    quotient.Runs (first s j) (second s j) (12+6*((j+1)/degreeLog j)) s.size := by
  let t := first s j
  have start0 : t.reg 0=.scalar (sizes (degreeLog j)) := rfl
  have start1 : t.reg 1=.scalar (degreeLog j) := rfl
  have start2 : t.reg 2=.scalar ((j:ℝ)+1) := rfl
  have start3 : t.reg 3=.scalar 1 := rfl
  have start6 : t.reg 6=.scalar (1/16) := rfl
  have ev : stride.exec t=some (atStep (setup t j) (steps j) 0) := by
    have eq : (sizes (degreeLog j):ℝ)*16⁻¹=(degree j:ℝ) := by simpa using scale j
    simp [stride,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,
      start0,start1,start2,start3,start6,Store.put,atStep,setup,steps,eq,show (j:ℝ)+1+1=j+2 by ring]
  have succ (i) : steps j (i+1)=steps j i+(if false then steps j i else degreeLog j) := by
    simp [steps,Nat.succ_mul]
  have run := count_runs (setup t j) (steps j) false (degreeLog j) (j+2) _
    rfl rfl rfl succ (steps_lt big)
  exact (Routine.seq_runs 0 (stride.sound 0 ev).1 run).mono
    (by change 10+1+(6*((j+1)/degreeLog j)+1)≤_;omega) (max_le le_rfl le_rfl)

end DCH.Unified.Bootstrap.Functor.Counter
