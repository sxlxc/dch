module

public import DCH.Hull.ChartGroupWriterArc
import Mathlib.Tactic

/-! A counted forward walk over one chunk keeps a pointer to the separating cutoff, including at a chunk boundary. -/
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


def divider : Option Point → Option Point → Leaf
  | none,_ => .top
  | some p,q => Sentinels.Symbolic.lower p q

theorem divider_right (p : Point) (prev : Option Point) :
    divider prev (some p)=Sentinels.Symbolic.upper p prev := by cases prev <;> rfl

structure Cursor (A : Finset ℕ) (c : Config) (m : Rows 6) (fb : Row) (prev : Option Point)
    (ps : List Point) (arcs : List Sentinels.Symbolic.Arc) (n : ℕ) (s : Work) : Prop where
  rest : PointsOn A c m (s.reg 5) ps
  zero : s.reg 6=.scalar 0
  last : Boundary c (mask m A) fb (s.reg 10) .bottom
  side : Boundary c (mask m A) fb (s.reg 11) (divider prev ps.head?)
  data : ArcStack c (mask m A) fb c.tag (s.reg 12) arcs
  count : s.reg 14=.scalar n

def advance : Slot.Primary.Text := ops [.assignment (.copy 13 5),.assignment (.copy 7 12),
  .assignment (.constant 0 6),.assignment (.constant 1 9),.assignment (.arithmetic .sub 14 9 14)]
def ahead (s : Work) (n : ℕ) :=
  ((((s.put 5 (s.reg 13)).put 12 (s.reg 7)).put 6 (.scalar 0)).put 9 (.scalar 1)).put 14 (.scalar n)

theorem advance_runs (s : Work) (count : s.reg 14=.scalar (n+1 : ℕ)) :
    (advance.code 0).Runs s (ahead s n) 10 s.size := by
  have ev : advance.exec s=some (ahead s n) := by
    simp [advance,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,ahead,Arithmetic.eval,count]
  exact (advance.sound 0 ev).1

def step : Program := .seq 0 look (.seq 0 recordArc (advance.code 0))
def pending : Comparison 16 := .less 6 14
def emitArcs : Program := .repeatWhile pending 0 step

theorem Cursor.test (cur : Cursor A c m fb prev ps arcs n s) :
    pending.target s=some (decide (0<n)) := by
  simp [pending,Comparison.target,cur.zero,cur.count]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
