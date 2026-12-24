module

public import DCH.Hull.ChartGroupWriterLimits
import Mathlib.Tactic

/-! One point allocation and two two-row cuts initialize the reusable endpoint storage. -/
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
def fallback : Program := .seq 0 push makeEnds

theorem fallback_runs (c : Config) (s : Work) (room : Space s m frame)
    (x : s.reg 0=.scalar fb.point.1) (y : s.reg 1=.scalar fb.point.2)
    (z : s.reg 2=.scalar fb.exponent) :
    ∃t k,fallback.Runs s t 128 (s.size+5) ∧ Space t k frame ∧ Preserves m k ∧
      Boundary c k fb (t.reg 10) .top ∧ Boundary c k fb (t.reg 7) .bottom := by
  obtain ⟨u,w,i,first,mid,more,ptr,row,_⟩ := push_four (A:=∅) s
    ⟨room.heap,room.apart,room.release,Finset.empty_subset _⟩
  have point : PointAt (Arena.project (Buckets.PairPage.mask w ∅)) i fb := ⟨_,row,x,y,z⟩
  obtain ⟨t,k,last,done_,ext,top,bot⟩ := makeEnds_runs c u mid ptr point
  rw [mask_nil] at top bot
  have cap := first.output_size
  exact ⟨t,k,(Routine.seq_runs 0 first last).mono le_rfl (by omega),⟨done_.heap,done_.apart,done_.release⟩,
    preserve more ext,top,bot⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
