module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowStage
import Mathlib.Tactic

/-! A single local report includes the next untouched neighbor at the right boundary. -/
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

theorem finalizeChunk_runs (s : Machine) (room : Buffer A s.base m frame)
    (ok : Draft tail_ A c m fb prev p xs ys rs h s) :
    ∃t k,finalizeChunk.Runs s t 28 (s.size+1) ∧ Buffer A t.base k frame ∧ Preserves m k ∧
      Listing tail_ A c k fb (afterPoint prev (p::xs)) ys (groupReport prev p xs (ys++tail_)::rs) h t := by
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
    (entry : Listing tail_ A c m fb prev ((p::xs)++ys) rs h s)
    (len : width h ((p::xs)++ys).length=(p::xs).length)
    (lt : Increasing (((p::xs)++ys)++tail_)) :
    let n := (p::xs).length
    ∃t k,issueChunk.Runs s t (108*n+42) (s.size+3*n+1) ∧ Buffer A t.base k frame ∧
      Preserves m k ∧ Listing tail_ A c k fb (afterPoint prev (p::xs)) ys (groupReport prev p xs (ys++tail_)::rs) h t := by
  obtain ⟨u,y,loop,mid,ext,ok⟩ := draft_runs s room entry len lt
  obtain ⟨t,k,put,out,more,result⟩ := finalizeChunk_runs u mid ok
  have := loop.output_size
  exact ⟨_,_,(Routine.seq_runs 0 loop put).mono (by omega) (by omega),
    out,preserve ext more,result⟩

theorem Listing.test {s : Machine} (ent : Listing tail_ A c m fb prev ps rs h s) :
    active.target s=some (decide (0<ps.length)) := by
  simp [active,Comparison.target,ent.zero,ent.count]

end Window
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
