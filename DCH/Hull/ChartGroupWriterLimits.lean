module

public import DCH.Hull.ChartGroupWriterBoundary
import Mathlib.Tactic

/-! Create the two unbounded endpoints from one shared fallback point. Both endpoint records use the same point pointer. -/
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

variable {m k frame z : Rows 6} {s t u : Work} {d : JoinDelete.Physical.Directory}
  {H : Rows 9} {mate : ℕ → ℕ} {i j a b : ℕ} {v : Fin 6 → Word} {c : Config} {fb : Row}
  {p r : Point} {ps xs ys : List Point} {w w' : Word} {ids : List ℕ} {xs' : List ℕ}

open Sentinels.Symbolic.RecordKeys.PageKeyMachine (PointAt)

def endsText : Slot.Primary.Text := ops [.assignment (.copy 7 8),.assignment (.copy 7 9)]
def saveTop : Slot.Primary.Text := assign (.copy 7 10)
def makeEnds : Program := .seq 0 (endsText.code 0)
  (.seq 0 (makeKey 2) (.seq 0 (saveTop.code 0) (makeKey 1)))

theorem makeEnds_runs {A : Finset ℕ} (c : Config) (s : Work) (room : Buffer A s m frame)
    (here : s.reg 7=.ptr i) (point : PointAt (Arena.project (Buckets.PairPage.mask m A)) i fb) :
    ∃t k,makeEnds.Runs s t 110 (s.size+4) ∧ Buffer A t k frame ∧ Preserves m k ∧
      Boundary c (Buckets.PairPage.mask k A) fb (t.reg 10) .top ∧ Boundary c (Buckets.PairPage.mask k A) fb (t.reg 7) .bottom := by
  let a := (s.put 8 (s.reg 7)).put 9 (s.reg 7)
  have ev : endsText.exec s=some a := rfl
  obtain ⟨b,y,first,mid,ext,top,keep,_⟩ := makeKey_runs (c:=c) (fb:=fb) a
    ⟨room.heap,room.apart,room.release,room.live⟩ .top here here point point
  let d := b.put 10 (b.reg 7)
  have move : saveTop.exec b=some d := rfl
  have left : d.reg 8=.ptr i := (keep 8 (by decide) (by decide) (by decide)).trans here
  have right : d.reg 9=.ptr i := (keep 9 (by decide) (by decide) (by decide)).trans here
  have stored := point_more point (restrict A ext)
  obtain ⟨t,k,last,done_,more,bot,safe,_⟩ := makeKey_runs (c:=c) (fb:=fb) d
    ⟨mid.heap,mid.apart,mid.release,mid.live⟩ .bottom left right stored stored
  have full := Routine.seq_runs 0 (endsText.sound 0 ev).1
    (Routine.seq_runs 0 first (Routine.seq_runs 0 (saveTop.sound 0 move).1 last))
  have cap : b.size≤s.size+2 := first.output_size
  refine ⟨t,k,full.mono le_rfl ?_,done_,preserve ext more,?_,bot⟩
  · change max s.size (max (s.size+2) (max b.size (b.size+2)))≤_
    omega
  · rw [safe 10 (by decide) (by decide) (by decide)]
    exact top.kept more

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
