module

public import DCH.Hull.ChartGroupWriterEdge
import Mathlib.Tactic

/-! The last arc uses the lower sentinel. Other arcs read the next shell without losing the cursor. -/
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


def empty : Comparison 16 := .equal 13 6
def bottom : Slot.Primary.Text := assign (.copy 10 7)
def seek : Program := .branch empty (bottom.code 0) crossing
def scan : Slot.Primary.Text := ops [.read 5 0 8,.read 8 5 8,.read 5 1 13,.assignment (.clear 6)]
def look : Program := .seq 0 (scan.code 0) seek

def Increasing (ps : List Point) := ps.Pairwise (fun p r => p.1<r.1)

theorem seek_runs (s : Work) (room : Buffer A s m frame) (ptr : s.reg 8=.ptr a)
    (card : Card c (mask m A) a p) (right : PointsOn A c m (s.reg 13) ps) (lt : Increasing (p::ps))
    (zero : s.reg 6=.nil) (last : Boundary c (mask m A) fb (s.reg 10) .bottom) :
    ∃t k,seek.Runs s t 57 (s.size+2) ∧ Buffer A t k frame ∧ Preserves m k ∧
      Boundary c (mask k A) fb (t.reg 7) (Sentinels.Symbolic.lower p ps.head?) ∧ Peek s t := by
  cases ps with
  | nil =>
    have yes : empty.target s=some true := by
      simp [empty,Comparison.target,zero,show s.reg 13=.nil from right]
    have go := (bottom.sound 0 (s:=s) (t:=s.put 7 (s.reg 10)) rfl).1
    have run := Routine.branch_runs (Q:=crossing) yes go
    exact ⟨_,m,run.mono (by decide) (max_le (Nat.le_add_right ..) (Nat.le_add_right ..)),
      ⟨room.heap,room.apart,room.release,room.live⟩,fun _ _ rd => rd,last,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons r ps =>
    have no : empty.target s=some false := by
      obtain ⟨_,_,_,_,_,at_,_⟩ := right
      simp [empty,Comparison.target,zero,at_]
    have step : p.1<r.1 := (List.pairwise_cons.mp lt).1 _ (.head _)
    obtain ⟨t,k,run,out,ext,edge_,keep⟩ := crossing_runs s room ptr card right step fb
    exact ⟨t,k,(Routine.branch_runs (P:=bottom.code 0) no run).mono le_rfl
      (max_le (Nat.le_add_right ..) le_rfl),out,ext,edge_,keep⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
