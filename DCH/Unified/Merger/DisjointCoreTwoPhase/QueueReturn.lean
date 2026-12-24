module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.QueueFrame
public import DCH.Unified.Merger.DisjointCoreWindow.Tape
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open GuardWindowBridge Schedule PerturbCmp Filter DisjointCoreBack

def queueMem (t : State) : TieBookWrapper.Mem := (low t).base (R:=16) (K:=16)

namespace Engine
variable {s t : State} {frame phy g : Heap} {m : ℕ} {raw : List Event}
    {pool : Finset Point} {es : Entries} {I J : Inputs} {K G : Finset Point} {L : List Point}

structure DirectoryAt (s : State) (frame phy g : Heap) (es : Entries) (raw : List Event) : Prop where
  records : DisjointCoreWindow.SavedTape g (saved s (cell 33)) es
  backing : Seed.Contains g frame
  outside : ∀ i ∈ raw.map Event.slot, i ∉ g
  paths : Seed.Contains phy frame
  apart : g.Disjoint phy

theorem queue_ready (pre : Cleanup.Pending s frame phy m pool es raw I J K G)
    (out : ScheduleOutput t phy pool es (Emit.collect raw []) I J K G L)
    (nil : (low t).reg 8 = .nil) (dir : (low t).reg 9 = saved s (cell 33))
    (fr : ∀ i ∉ raw.map Event.slot, t.heap.lookup i = frame.lookup i)
    (data : DirectoryAt s frame phy g es raw) :
    ∃ f, Nonempty (QueueInput (queueMem t) (Emit.collect raw []) f phy) := by
  obtain ⟨f,part,sub,stream,distinct⟩ :=
    Emit.queue_frame pre out fr data.backing data.outside data.paths data.apart
  obtain ⟨separate,present⟩ := Emit.on_heap stream sub
  have path := data.records.rows
  rw [← dir] at path
  exact ⟨f,⟨⟨⟨g,es,pool,part,path,data.records.keys,data.records.unique,
    data.records.cap,stream,out.unique,sub,out.head,nil⟩,distinct,separate,present⟩⟩⟩

theorem bridge_runs (pre : Cleanup.Pending s frame phy m pool es raw I J K G)
    (out : ScheduleOutput t phy pool es (Emit.collect raw []) I J K G L)
    (nil : (low t).reg 8 = .nil) (dir : (low t).reg 9 = saved s (cell 33))
    (fr : ∀ i ∉ raw.map Event.slot, t.heap.lookup i = frame.lookup i)
    (data : DirectoryAt s frame phy g es raw) :
    let events := Emit.collect raw []
    ∃ u f qs rs, bridgeQueueCoreRoutine.Runs (queueArgs (queueMem t)) u
      (queueWork events.length rs) (t.size + 2*L.length+12) ∧ Drained events f u.heap qs rs := by
  obtain ⟨f,⟨ready⟩⟩ := queue_ready pre out nil dir fr data
  obtain ⟨u,qs,rs,go,done⟩ := bridgeQueueCoreRoutine_runs ready
  refine ⟨u,f,qs,rs,go.mono le_rfl ?_,done⟩
  have := out.small
  change t.size + _ ≤ _
  omega

end Engine

end DCH.Unified.Merger.DisjointCoreTwoPhase
