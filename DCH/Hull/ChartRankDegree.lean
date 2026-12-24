module

public import DCH.Hull.ChartRankCounter
import Mathlib.Tactic

/-! The power of two prescribed by the paper is rounded down. Test
against j + 1 so powers of two themselves stay in the new epoch. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

variable {j K : ℕ}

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

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
