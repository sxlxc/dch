module

public import DCH.Hull.ChartRankDegree
import Mathlib.Tactic

/-! The first cursor beyond j + 1 gives the number of available ranks.
No integer division instruction is required. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

variable {j K : ℕ}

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

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
