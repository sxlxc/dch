module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowLayout
import Mathlib.Tactic

/-! Compute the left exterior key by inspecting one neighboring shell. -/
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
open Buckets.Stream (Input)
namespace Window
variable {A : Finset ℕ} {m k frame : Rows 6} {c : Config} {fb : Row} {p : Point}
  {ps xs ys tail_ : List Point} {prev : Option Point} {h : ℕ}
  {cs : List (List Point)} {rs : List Sentinels.Symbolic.Report}

/-- In register 8, a pointer denotes the last point of the left survivor.
At the far left the register is nil. Register 5 names the new window. -/
def CursorAt (A : Finset ℕ) (c : Config) (m : Rows 6) (s : Work)
    (ps : List Point) : Option Point → Prop
  | none => s.reg 8=.nil ∧ PointsOn A c m (s.reg 5) ps
  | some p => PointsOn A c m (s.reg 8) (p::ps)

def clear : Slot.Primary.Text := assign (.clear 6)
def previous : Slot.Primary.Text := assign (.copy 8 5)
def start : Slot.Primary.Text := ops [.assignment (.copy 13 5),.assignment (.copy 7 11)]
def leftKey : Program := .seq 0 (previous.code 0) (.seq 0 look (start.code 0))
def leftEdge : Comparison 16 := .equal 8 6
def align : Program := .seq 0 (clear.code 0) (.branch leftEdge (assign (.copy 11 11) |>.code 0) leftKey)

theorem leftKey_runs (s : Work) (room : Buffer A s m frame)
    (src : PointsOn A c m (s.reg 8) (p::ps)) (lt : Increasing (p::ps))
    (last : Boundary c (mask m A) fb (s.reg 10) .bottom) :
    ∃t k,leftKey.Runs s t 73 (s.size+2) ∧ Buffer A t k frame ∧ Preserves m k ∧
      PointsOn A c k (t.reg 5) ps ∧ Boundary c (mask k A) fb (t.reg 10) .bottom ∧
      Boundary c (mask k A) fb (t.reg 11) (divider (some p) ps.head?) := by
  let u := s.put 5 (s.reg 8)
  have read := (previous.sound 0 (s:=s) (t:=u) rfl).1
  obtain ⟨v,k,go,ready,ext,data⟩ := look_runs u (m:=m)
    ⟨room.heap,room.apart,room.release,room.live⟩ src lt last
  let t := (v.put 5 (v.reg 13)).put 11 (v.reg 7)
  have ev : start.exec v=some t := by
    simp [start,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,t]
  have run := Routine.seq_runs 0 read (Routine.seq_runs 0 go (start.sound 0 ev).1)
  refine ⟨t,k,run.mono le_rfl (max_le (Nat.le_add_right ..) (max_le le_rfl go.output_size)),
    ⟨ready.heap,ready.apart,ready.release,ready.live⟩,ext,data.rest,?_,data.side⟩
  change Boundary _ _ _ (v.reg 10) _
  rw [data.last];exact last.kept ext

theorem align_runs (s : Work) (room : Buffer A s m frame)
    (src : CursorAt A c m s ps prev) (lt : Increasing (prev.toList++ps))
    (last : Boundary c (mask m A) fb (s.reg 10) .bottom)
    (first : Boundary c (mask m A) fb (s.reg 11) .top) :
    ∃t k,align.Runs s t 77 (s.size+2) ∧ Buffer A t k frame ∧ Preserves m k ∧
      PointsOn A c k (t.reg 5) ps ∧ Boundary c (mask k A) fb (t.reg 10) .bottom ∧
      Boundary c (mask k A) fb (t.reg 11) (divider prev ps.head?) := by
  let u := s.put 6 .nil
  have zero := (clear.sound 0 (s:=s) (t:=u) rfl).1
  let stay : Slot.Primary.Text := assign (.copy 11 11)
  cases prev with
  | none =>
    obtain ⟨off,rest⟩ := src
    have test : leftEdge.target u=some true := by simp [leftEdge,Comparison.target,u,Store.put,off]
    have ev : stay.exec u=some u := by simp [stay,assign,Script.exec,Atom.exec,Assignment.eval,Store.put]
    have run := Routine.seq_runs 0 zero (Routine.branch_runs (Q:=leftKey) test (stay.sound 0 ev).1)
    exact ⟨u,m,run.mono (by decide) (max_le (Nat.le_add_right ..) (max_le (Nat.le_add_right ..) (Nat.le_add_right ..))),
      ⟨room.heap,room.apart,room.release,room.live⟩,fun _ _ rd => rd,rest,last,first⟩
  | some p =>
    have data : PointsOn A c m (s.reg 8) (p::ps) := src
    have test : leftEdge.target u=some false := by
      obtain ⟨_,_,_,_,_,ptr,_⟩ := data
      simp [leftEdge,Comparison.target,u,Store.put,ptr]
    obtain ⟨t,k,go,next,ext,post⟩ := leftKey_runs u
      ⟨room.heap,room.apart,room.release,room.live⟩ data lt last
    have run := Routine.seq_runs 0 zero (Routine.branch_runs (P:=stay.code 0) test go)
    exact ⟨t,k,run.mono (by decide) (max_le (Nat.le_add_right ..) (max_le (Nat.le_add_right ..) le_rfl)),next,ext,post⟩

end Window
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
