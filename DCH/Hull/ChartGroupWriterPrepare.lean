module

public import DCH.Hull.ChartGroupWriterLayout
import Mathlib.Tactic

/-! Compute the width from the counted root. Save the upper boundary and subtract exactly the chosen width. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
open PointerMachine HeapFrame Parametric Kinetic IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Slot.Primary (Reg Work Program)
open BucketMemory.Native.Historical (Preserves SideAt)
open Sentinels.Symbolic.RecordKeys (Row Key)
open Buckets (Config PairAt)
open scoped Classical

open Buckets.PairPage (mask mask_keep)
variable {A : Finset ℕ}
variable {m k frame z : Rows 6} {s t u : Work} {d : JoinDelete.Physical.Directory}
  {H : Rows 9} {mate : ℕ → ℕ} {i j a b : ℕ} {v : Fin 6 → Word} {c : Config} {fb : Row}
  {p r : Point} {ps xs ys : List Point} {w w' : Word} {ids : List ℕ} {xs' : List ℕ}

open Sentinels.Symbolic (Leaf Arc Report edge upper lower)
open Buckets.Packet (ArcStack)
variable {prev : Option Point} {n : ℕ} {arcs : List Sentinels.Symbolic.Arc}


variable {h : ℕ} {cs : List (List Point)} {rs : List Sentinels.Symbolic.Report}


abbrev Machine := PointerMachine.Store (16+4) 6
abbrev Routine20 := Routine (16+4) 6
abbrev Script20 := Script (16+4) 6

def pick : Script20 := .seq (assign (.arithmetic .add 17 17 0))
  (.branch (.less 18 0) (assign (.copy 18 14)) (assign (.copy 17 14)))

def reduce : Script20 := ops [.assignment (.arithmetic .sub 18 14 18),
    .assignment (.copy 11 19),.assignment (.clear 12)]

def setup : Script20 := .seq pick reduce

def chosen (s : Machine) (h n : ℕ) :=
  (s.put 0 (.scalar ((h:ℝ)+h))).put 14 (.scalar (width h n))

theorem pick_ok (s : Machine) (unit : s.reg 17=.scalar h) (amount : s.reg 18=.scalar n) :
    pick.exec s=some (chosen s h n) := by
  have iff_ : ((n:ℝ)<(h:ℝ)+h) ↔ n<2*h := by rw [two_mul];norm_cast
  by_cases small : n<2*h
  · simp [pick,assign,Script.exec,Atom.exec,Comparison.target,Assignment.eval,Arithmetic.eval,
      Store.put,chosen,unit,amount,width,small,iff_]
  · simp [pick,assign,Script.exec,Atom.exec,Comparison.target,Assignment.eval,Arithmetic.eval,
      Store.put,chosen,unit,amount,width,small,iff_]

def prepare (s : Machine) (h : ℕ) (xs ys : List Point) :=
  (((chosen s h (xs++ys).length).put 18 (.scalar ys.length)).put 19 (s.reg 11)).put 12 .nil

theorem setup_ok (s : Machine) (unit : s.reg 17=.scalar h)
    (amount : s.reg 18=.scalar (xs++ys).length)
    (chosen_ : width h (xs++ys).length=xs.length) :
    (setup.code 0).Runs s (prepare s h xs ys) 11 s.size := by
  have ev : setup.exec s=some (prepare s h xs ys) := by
    unfold setup
    rw [Script.exec,pick_ok s unit amount]
    rw [List.length_append] at chosen_
    simp [reduce,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,
      prepare,chosen,amount,chosen_]
  exact (setup.sound 0 ev).1

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
