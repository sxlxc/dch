module
public import DCH.Unified.Merger.TwoPhaseEngine.PublishFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreTwoPhase CertRefine
open TieBookWrapper (Heap Split)
open GuardWindowBridge Schedule DisjointCoreBack DisjointCoreTwoPhase.Engine
open scoped Classical

/-- Search owns the saved tape separately. Every other row, including
the two archives, the tickets and the dividers, remains in its frame. -/
def ExactQueue (t : State) (out divHeap frame phy : Heap) (events : List Event) :=
  ∃ rest, ∃ q : QueueInput (queueMem t) events (out ∪ (divHeap ∪ rest)) phy,
    Split frame q.saved rest ∧ Split (divHeap ∪ rest) divHeap rest ∧
    Split (out ∪ (divHeap ∪ rest)) out (divHeap ∪ rest)

theorem exact_queue {s t : State} {out divHeap frame phy tape src : Heap}
    {n pool es raw I J K G xs}
    (pre : Cleanup.Pending s src phy n pool es raw I J K G)
    (sched : ScheduleOutput t phy pool es (Emit.collect raw []) I J K G xs)
    (nil : (low t).reg 8 = .nil) (ptr : (low t).reg 9 = saved s (cell 33))
    (fr : ∀ i ∉ raw.map Event.slot, t.heap.lookup i = src.lookup i)
    (dir : DirectoryAt s src phy tape es raw)
    (sub : Seed.Contains tape (divHeap ∪ frame))
    (sp : Split t.heap out (divHeap ∪ frame)) (off : divHeap.Disjoint frame)
    (keys : divHeap.keys = (dividers (Emit.collect raw [])).toFinset) :
    ExactQueue t out divHeap frame phy (Emit.collect raw []) := by
  obtain ⟨g,part,inc,stream,nd⟩ :=
    Emit.queue_frame pre sched fr dir.backing dir.outside dir.paths dir.apart
  obtain ⟨apart,present⟩ := Emit.on_heap stream inc
  have backing : Seed.Contains tape frame := by
    intro i r lk
    have read := sub _ _ lk
    have no : i ∉ divHeap := by
      intro hit
      apply part.sep i (Finmap.mem_of_lookup_eq_some lk)
      apply present
      rwa [← List.mem_toFinset,← keys,Finmap.mem_keys]
    rwa [Finmap.lookup_union_right no] at read
  obtain ⟨rest,split,_⟩ := separate backing
  rw [split.eq] at sp off
  obtain ⟨full,outer,inner⟩ := sp.rotate off split.sep
  have eq : g = out ∪ (divHeap ∪ rest) := by
    apply Finmap.ext_lookup
    intro i
    by_cases m : i ∈ tape
    · rw [Finmap.lookup_eq_none.mpr (part.sep _ m),Finmap.lookup_eq_none.mpr (full.sep _ m)]
    exact (show t.heap.lookup i = g.lookup i by rw [part.eq,Finmap.lookup_union_right m]).symm.trans
      (by rw [full.eq,Finmap.lookup_union_right m])
  subst g
  have path := dir.records.rows
  rw [← ptr] at path
  exact ⟨rest,⟨⟨tape,es,pool,full,path,dir.records.keys,dir.records.unique,dir.records.cap,
    stream,sched.unique,inc,sched.head,nil⟩,nd,apart,present⟩,split,⟨rfl,inner⟩,⟨rfl,outer⟩⟩

end DCH.Unified.Merger.TwoPhaseEngine
