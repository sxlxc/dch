module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Complete
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforePublishProgram
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeSuffix
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseDeepPrice
import all DCH.Unified.Merger.PhysMergerFinal.Finish.Complete
import all DCH.Unified.Merger.PhysMergerFinal.Resume
import all DCH.Unified.Merger.PhysMergerFinal.Edit
import Mathlib.Tactic

/-! Combine a shallow edit ending in a gap scan with the deep edit dispatcher. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

open StaticCore
open TieBookWrapper (DisjointPaddedMerger)
set_option maxRecDepth 16384
set_option maxHeartbeats 800000

namespace Before
open Codec
variable {α β : ℕ}
namespace Producer
variable (a : Producer α β)

theorem capacity : R_core ≤ Finish.width a.reserve :=
  Start.editRoom.trans (Nat.le_add_right ..)

theorem capacity' : R_core ≤ Finish.width a.reserve + 2 + 2 :=
  (a.capacity.trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)

def opening (flip side : Bool) : Finish.Code a.reserve :=
  let r := arg a.reserve 19
  Routine.seq r (Remembered.program a.save)
    (Routine.seq r (a.observer.program flip side) (a.code flip side))


def present (flip side : Bool) : Routine (Finish.width a.reserve + 2 + 2) 10 :=
  let r := Repack.place a.capacity 8
  Routine.seq (Fuse.Machine.preserve a.capacity 8)
    ((Routine.seq r (Repack.load a.capacity) ((a.opening flip side).bank 2)).bank 2)
    (Fuse.suffix a.capacity flip (a.action flip side))

def support := max (max a.C (Before.space a.C))
  (Before.time a.C (C_back+(Traversal.indexed α β).pricing.rate) + 10)

abbrev priceFront :=
  SpineRepair.allowance (Start.editRate+7+a.observer.time) Start.editSpace a.support

private theorem payment {A T i j k n m w : ℕ}
    (paid : i+j+w ≤ k+T*(1+n+m)) :
    i+(j+5)+w ≤ k+max A (T+10)*(1+n+m) := by
  have le := Nat.mul_le_mul_right (1+n+m) (le_max_right A (T+10))
  rw [Nat.add_mul] at le
  omega

theorem present_runs :
    ShallowRuns (Fuse.indexed α β weight) a.capacity' a.priceFront a.present := by
  intro D root I K u k h J G side p xs flip f x input rep legal sp ptr top dir pkt
  let saved : Store (Finish.width a.reserve+2) 10 := input.base
  let scratch' := input.extra (R:=Finish.width a.reserve+2) (K:=2)
  let s : Finish.State a.reserve := saved.base
  obtain ⟨scratch,opening,memo⟩ :=
    Remembered.viewRuns a.save (t:=s) rep.graph legal sp ptr top
  obtain ⟨y,mid,out,job,_,_,run,enc,record,bits,built,same,_,trace,front⟩ :=
    Start.beginView_runs_at (s:=s.base) rep.graph (rep.guards legal) legal sp ptr top dir pkt
  have ready : Shallow (Fuse.indexed α β weight) D root I K u k h job.x p := same.symm ▸ rep
  have held := And.intro (show (Traversal.indexed α β).holds job.x I K from ready.extra) ready.graph
  obtain ⟨observed,first,preserved,seen⟩ :=
    a.observer.run trace held legal built sp ptr front memo
  obtain ⟨t,n,produce,wire⟩ :=
    a.runs (s:=Start.initialState s.base) legal sp ptr top dir pkt run job built
      held enc y record bits observed preserved seen

  obtain ⟨z,v,j,g,w,finish_,rootAt,after,result,keep,paid⟩ :=
    WireInput.suffix_runs a.capacity wire ready legal dir produce.output_size scratch'
  obtain ⟨row,head,left,right⟩ := Repack.retain (job:=job) ready sp
  let idx := Repack.place a.capacity 8
  have pre := Repack.load_runs a.capacity saved ptr head left right
  let r := arg a.reserve 19
  have inner := Routine.seq_runs r opening (Routine.seq_runs r first produce)
  have body := Routine.bank_runs _ (Repack.save job.lo job.hi) inner
  have half := Routine.bank_runs _ scratch' (Routine.seq_runs idx pre body)
  rw [show saved.extend scratch' = input from Store.extend_base _] at half
  have whole := Routine.seq_runs (Fuse.Machine.preserve a.capacity 8) half finish_

  have mem := SpineRepair.memory (time:=Start.editRate+7+a.observer.time) (space:=Start.editSpace)
    (cost:=a.support) (n:=volume I+xs.length) (f:=f.keys.card)
  have suf := (le_max_right ..).trans mem
  have src := (le_max_left ..).trans mem
  have cap (A : ℕ) (hle : A ≤ a.support) :
      A*(volume I+xs.length)+f.keys.card ≤ a.priceFront*(volume I+xs.length)+f.keys.card :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hle) _).trans suf
  have init : input.size ≤ a.priceFront*(volume I+xs.length)+f.keys.card :=
    first.input_size.trans src
  have bill := StrongRepair.account (time:=Start.editRate) (stamp:=a.observer.time)
      (space:=Start.editSpace) (payment (A:=max a.C (Before.space a.C)) paid)
  have frontBound := cap a.C ((le_max_left ..).trans (le_max_left ..))
  have backBound := cap (Before.space a.C) ((le_max_right ..).trans (le_max_left ..))
  exact ⟨z,v,j,g,_,whole.mono le_rfl (max_le (max_le init
    (max_le init (max_le src frontBound))) backBound),rootAt,after,result,keep,by
      unfold priceFront support
      omega⟩

theorem shallow : EditRuns (Fuse.indexed α β weight) false a.capacity' (a.priceFront+25)
      (processSurface a.capacity' a.present) :=
  surfaced a.present_runs

end Producer
end Before
end DCH.Unified.Merger.PhysMergerFinal.Finish
