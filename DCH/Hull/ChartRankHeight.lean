module

public import DCH.Hull.ChartRankStride
import Mathlib.Tactic

/-! Compute the cap of the block table and the height of its complete
tournament. The final threshold is the number of available leaves. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

variable {j K : ℕ}

def cap : Text := ops [.assignment (.arithmetic .add 3 1 7),
  .assignment (.arithmetic .sub 6 3 8),.assignment (.arithmetic .mul 8 7 2),
  .assignment (.constant 1 0),.assignment (.constant 0 1)]

def ready (s : Mem) (j : ℕ) :=
  ((s.put 7 (.scalar (rankBudget j))).put 8 (.scalar (degree j-1 : ℕ))).put 2 (.scalar (blockCap j))

def height : Code := .seq 0 (cap.code 0) (count true)

def third (s : Mem) (j : ℕ) :=
  atStep (ready (second s j) j) (fun i => 2^i) (epochHeight j)

theorem height_runs (s : Mem) (j : ℕ) :
    height.Runs (second s j) (third s j) (12+6*epochHeight j) s.size := by
  let t := second s j
  have start1 : t.reg 1=.scalar ((j+1)/degreeLog j : ℕ) := rfl
  have start3 : t.reg 3=.scalar 1 := rfl
  have start6 : t.reg 6=.scalar (degree j) := rfl
  have pos : 1≤degree j := Nat.one_le_pow _ _ (by decide)
  have ev : cap.exec t=some (atStep (ready t j) (fun i => 2^i) 0) := by
    simp [cap,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,
      start1,start3,start6,Store.put,atStep,ready,rankBudget,blockCap,Nat.cast_sub pos]
  have succ (i : ℕ) : (2:ℕ)^(i+1)=2^i+(if true then 2^i else degreeLog j) := by
    simp [pow_succ];ring
  have run := count_runs (ready t j) (fun i => 2^i) true (degreeLog j)
    (blockCap j) (epochHeight j) rfl rfl rfl succ
    (fun _ => Nat.lt_clog_iff_pow_lt (by decide))
  exact (Routine.seq_runs 0 (cap.sound 0 ev).1 run).mono
    (by change 10+1+(6*epochHeight j+1)≤_;omega) (max_le le_rfl le_rfl)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
