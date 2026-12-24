module

public import DCH.Hull.ChartGroupWriterPushReport
import Mathlib.Tactic

/-! Publish one report row, preserving its arc stack, both exterior keys and the suffix cursor. -/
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


def finalizeChunk : Routine20 := .seq 0 (reportArgs.code 0) putRow
def issueChunk : Routine20 := .seq 0 draft finalizeChunk
def active : Comparison 20 := .less 6 18
def chunks : Routine20 := .repeatWhile active 0 issueChunk

theorem finalizeChunk_runs (s : Machine) (room : Buffer A s.base m frame)
    (ok : Draft A c m fb prev p xs ys rs h s) :
    ∃t k,finalizeChunk.Runs s t 28 (s.size+1) ∧ Buffer A t.base k frame ∧ Preserves m k ∧
      Listing A c k fb (afterPoint prev (p::xs)) ys (groupReport prev p xs ys::rs) h t := by
  obtain ⟨t,k,put,out,ext,pushed⟩ :=
    putRow_runs (staged s) ⟨room.heap,room.apart,room.release,room.live⟩
  have full := Routine.seq_runs 0 (reportArgs_runs s) put
  obtain ⟨i,v,ptr,rd,next,arcs,lo,hi⟩ := pushed.row
  obtain ⟨a,left,low⟩ := ok.ready.side.kept ext
  obtain ⟨b,right,high⟩ := ok.high.kept ext
  refine ⟨t,k,full.mono le_rfl (max_le (Nat.le_add_right ..) le_rfl),out,ext,
    ?_,pushed.zero.trans ok.ready.zero,?_,?_,?_,pushed.width.trans ok.unit,pushed.left.trans ok.count⟩
  · rw [pushed.cursor];exact ok.ready.rest.more ext
  · rw [pushed.bottom];exact ok.ready.last.kept ext
  · rw [pushed.side];exact ok.ready.side.kept ext
  · refine ⟨i,v,ptr,rd,⟨a,b,lo.trans left,hi.trans right,low,high⟩,?_,?_⟩
    · rw [arcs];exact arcs_more ok.ready.data ext
    · rw [next];exact input_more ok.data ext

theorem issueChunk_runs (s : Machine) (room : Buffer A s.base m frame)
    (entry : Listing A c m fb prev ((p::xs)++ys) rs h s)
    (len : width h ((p::xs)++ys).length=(p::xs).length)
    (lt : Increasing ((p::xs)++ys)) :
    let n := (p::xs).length
    ∃t k,issueChunk.Runs s t (108*n+42) (s.size+3*n+1) ∧ Buffer A t.base k frame ∧
      Preserves m k ∧ Listing A c k fb (afterPoint prev (p::xs)) ys (groupReport prev p xs ys::rs) h t := by
  obtain ⟨u,y,loop,mid,ext,ok⟩ := draft_runs s room entry len lt
  obtain ⟨t,k,put,out,more,result⟩ := finalizeChunk_runs u mid ok
  have := loop.output_size
  exact ⟨_,_,(Routine.seq_runs 0 loop put).mono (by omega) (by omega),
    out,preserve ext more,result⟩

theorem Listing.test {s : Machine} (ent : Listing A c m fb prev ps rs h s) :
    active.target s=some (decide (0<ps.length)) := by
  simp [active,Comparison.target,ent.zero,ent.count]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
