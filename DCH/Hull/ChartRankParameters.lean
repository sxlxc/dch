module

public import DCH.Hull.ChartRankHeight
import Mathlib.Tactic

/-! Initialization and the three loops in one run. A null header
selects the first exponent. Registers ten and eleven hold caller data. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

variable {j K : ℕ}

def init : Text := .seq (assign (.clear 9))
  (.branch (.equal 5 9) (assign (.constant 256 5)) .skip)

def parameters : Code := .seq 0 (init.code 0) (.seq 0 logarithm (.seq 0 quotient height))

theorem init_runs (s : Mem) (level : Header.Level (s.reg 5) j) :
    ∃ t,(init.code 0).Runs s t 4 s.size ∧ t.heap=s.heap ∧ t.reg 5=.scalar j ∧ t.reg 9=.nil ∧ t.reg 10=s.reg 10 ∧ t.reg 11=s.reg 11 := by
  rcases level with ⟨rfl,blank⟩|set
  · let t := (s.put 9 .nil).put 5 (.scalar 256)
    have ev : init.exec s=some t := by
      simp [init,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,Store.put,t,blank]
    exact ⟨t,(init.sound 0 ev).1,rfl,by norm_num [t,Store.put],rfl,rfl,rfl⟩
  · let t := s.put 9 .nil
    have ev : init.exec s=some t := by
      simp [init,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,Store.put,t,set]
    exact ⟨t,(init.sound 0 ev).1,rfl,set,rfl,rfl,rfl⟩

structure Values (t : Mem) (j : ℕ) : Prop where
  leaves : t.reg 0=.scalar (2^epochHeight j : ℕ)
  height : t.reg 1=.scalar (epochHeight j)
  capacity : t.reg 2=.scalar (blockCap j)
  one : t.reg 3=.scalar 1
  bits : t.reg 4=.scalar (degreeLog j)
  exponent : t.reg 5=.scalar j
  group : t.reg 6=.scalar (degree j)
  ranks : t.reg 7=.scalar (rankBudget j)
  full : t.reg 8=.scalar (degree j-1 : ℕ)
  blank : t.reg 9=.nil

theorem parameters_runs (s : Mem) (level : Header.Level (s.reg 5) j) (big : 256≤j) :
    ∃t,parameters.Runs s t (48*(j+1)) s.size ∧ t.heap=s.heap ∧ Values t j ∧
      t.reg 10=s.reg 10 ∧ t.reg 11=s.reg 11 := by
  obtain ⟨a,init_,heap,reg,blank,kept⟩ := init_runs s level
  have full := Routine.seq_runs 0 init_ (Routine.seq_runs 0 (log_runs a reg big)
    (Routine.seq_runs 0 (quotient_runs a big) (height_runs a j)))
  refine ⟨third a j,full.mono ?_ ?_,heap,
    ⟨rfl,rfl,rfl,rfl,rfl,reg,rfl,rfl,rfl,blank⟩,?_,?_⟩
  · have h := (epoch_scales big).2.1
    have top := Nat.div_le_self (j+1) (degreeLog j)
    have bits : degreeLog j≤j := (Nat.sub_le ..).trans (Nat.log_le_self ..)
    omega
  · simp [Store.size,heap]
  · exact kept.1
  · exact kept.2

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Blocks
