module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowRetire
import Mathlib.Tactic

/-! Keep the retirement stack and its two exterior cursors in one protected record. -/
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

open Buckets.Packet (LineStack)
variable {head_ prior : Word} {offset : ℕ}

def Record (c : Config) (m : Rows 6) (head_ prior : Word) (offset : ℕ) (ps : List Point) :=
  ∃i row,head_=.ptr i ∧ m.lookup i=some row ∧ row 1=prior ∧ row 2=.scalar offset ∧
    LineStack c m (row 0) (ps.map c.tag).reverse

theorem Record.more (r : Record c m head_ prior offset ps) (ext : Preserves m k) :
    Record c k head_ prior offset ps := by
  obtain ⟨i,row,ptr,rd,p,n,stack⟩ := r
  exact ⟨i,row,ptr,ext _ _ rd,p,n,stack_more stack ext⟩

def arrange : Slot.Primary.Text := ops [.assignment (.copy 8 1),.assignment (.copy 9 2)]
def record : Program := .seq 0 retire (.seq 0 (arrange.code 0) push)

theorem record_runs (s : Work) (room : Buffer A s m frame)
    (src : PointsOn A c m (s.reg 5) (ps++tail_)) (count : s.reg 14=.scalar ps.length)
    (addr : s.reg 8=prior) (res : s.reg 9=.scalar offset) :
    ∃t k,record.Runs s t (40*ps.length+29) (s.size+ps.length+1) ∧
      Buffer A t k frame ∧ Preserves m k ∧ Record c (mask k A) (t.reg 7) prior offset ps := by
  obtain ⟨a,z,run,mid,ext,kept,_,stack⟩ := retire_runs s room src count
  let b := (a.put 1 (a.reg 8)).put 2 (a.reg 9)
  have ev : arrange.exec a=some b := by simp [arrange,ops,Script.exec,Atom.exec,Assignment.eval,b,Store.put]
  obtain ⟨t,k,i,row,go,out,more,ptr,rd,fields,_⟩ :=
    protected_push b (A:=A) (m:=z) (frame:=frame) ⟨mid.heap,mid.apart,mid.release,mid.live⟩
  have all_ := Routine.seq_runs 0 run (Routine.seq_runs 0 (arrange.sound 0 ev).1 go)
  have size := run.output_size
  have eq : b.size=a.size := rfl
  have key : row 0=a.reg 0 := fields 0
  refine ⟨t,k,all_.mono (by rw [show arrange.cost=4 from rfl]) (by omega),out,preserve ext more,
    i,row,ptr,rd,(fields 1).trans ((kept 8 (by decide) (by decide) (by decide)).trans addr),
    (fields 2).trans ((kept 9 (by decide) (by decide) (by decide)).trans res),?_⟩
  rw [key]
  exact stack_more stack (restrict A more)

end Window
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
