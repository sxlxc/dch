module

public import DCH.Hull.ChartGroupWriterCursor
import Mathlib.Tactic

/-! One arc, including both endpoint lookup and the branch-independent cursor advance. -/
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


theorem step_runs (s : Work) (room : Buffer A s m frame) (lt : Increasing (p::ps))
    (cur : Cursor A c m fb prev (p::ps) arcs (n+1) s) :
    ∃t k,step.Runs s t 106 (s.size+3) ∧ Buffer A t k frame ∧ Preserves m k ∧
      Cursor A c k fb (some p) ps (arc p prev ps.head?::arcs) n t := by
  obtain ⟨u,y,run,mid,ext,entry⟩ := look_runs s room cur.rest lt cur.last
  obtain ⟨a,ptr,card⟩ := entry.short
  have high : Boundary c (mask y A) fb (u.reg 11) (Sentinels.Symbolic.upper p prev) := by
    rw [entry.high,←divider_right];exact cur.side.kept ext
  have old : ArcStack c (mask y A) fb c.tag (u.reg 12) arcs := by
    rw [entry.stack];exact arcs_more cur.data ext
  obtain ⟨v,k,write,out,more,data,last,side,next,amt⟩ :=
    pack_runs u mid ptr card entry.side high old
  have finish := advance_runs v (amt.trans (entry.left.trans cur.count))
  have full := Routine.seq_runs 0 run (Routine.seq_runs 0 write finish)
  have keep := preserve ext more
  refine ⟨ahead v n,k,full.mono le_rfl ?_,⟨out.heap,out.apart,out.release,out.live⟩,keep,
    ?_,rfl,?_,?_,data,rfl⟩
  · have := run.output_size;have := write.output_size;omega
  · change PointsOn A c k (v.reg 13) ps
    rw [next];exact entry.rest.more more
  · change Boundary c (mask k A) fb (v.reg 10) _
    rw [last,entry.last];exact cur.last.kept keep
  · change Boundary c (mask k A) fb (v.reg 11) _
    rw [side];exact entry.side.kept more

def afterPoint (prev : Option Point) (ps : List Point) := ps.getLast?.or prev

theorem after_cons (p : Point) (prev : Option Point) (ps : List Point) :
    afterPoint prev (p::ps)=afterPoint (some p) ps := by
  cases ps with
  | nil => rfl
  | cons x xs =>
    simp [afterPoint,List.getLast?_cons]

theorem next_point (xs ys : List Point) :
    (xs++ys).head?=xs.head?.or ys.head? := by cases xs <;> rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
