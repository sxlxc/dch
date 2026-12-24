module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.EventHeap
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Output
public import DCH.Unified.Merger.DisjointCoreTwoPhase.RetiredSites
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open GuardWindowBridge Schedule DisjointCoreBack PerturbCmp Filter
open Engine Emit

variable {s t : State} {frame phy g base : Heap} {m : ℕ} {raw : List Event}
    {pool : Finset Point} {es : Entries} {I J : Inputs} {K G : Finset Point} {L : List Point}

theorem Cleanup.Retired.size (h : Cleanup.Retired s frame m) :
    s.size = m + frame.keys.card := by
  obtain ⟨_,part,_,rfl⟩ := h.rows
  exact part.size

/-- The same complement works before and after physical destruction, including
when two occurrences collapse to one event and its next pointer changes. -/
theorem Cleanup.Pending.reclaimed (pre : Cleanup.Pending s frame phy m pool es raw I J K G)
    (out : ScheduleOutput t phy pool es (collect raw []) I J K G L)
    (size : t.size + raw.length + m = s.size + (collect raw []).length)
    (fr : ∀ i ∉ raw.map Event.slot, t.heap.lookup i = frame.lookup i)
    (part : Split frame (eventHeap raw) base) :
    Split t.heap (eventHeap (collect raw [])) base := by
  obtain ⟨k,sp⟩ := stream_split out.stream
  have fin : k.keys.card = base.keys.card := by
    rw [pre.garbage.size,Store.size,sp.size,part.size,event_size out.unique,event_size pre.nd] at size
    omega
  rwa [← same_frame part sp fr fin]

/-- Assemble the precondition from the retired descriptors and the
raw event rows. The surviving frame includes the saved directory. -/
theorem Cleanup.pending_of_lists {dead : Heap} {retired : List SiteData}
    (part : Split s.heap dead frame) (sites : Cleanup.RetiredSites dead (saved s (cell 29)) retired)
    (stream : LocalSearch.Stream frame phy pool es raw)
    (head : saved s (Emit.source 3) = headE raw) (nd : (raw.map Event.slot).Nodup)
    (geo : ∀ᶠ τ in levels, Occurrences raw τ (painted τ I K) (painted τ J G))
    (tape : DisjointCoreWindow.SavedTape g (saved s (cell 33)) es)
    (events : Split frame (eventHeap raw) base) (dir : Split base g phy) :
    Cleanup.Pending s frame phy dead.keys.card pool es raw I J K G ∧
      DirectoryAt s frame phy g es raw ∧ dead.keys.card ≤ 5*retired.length := by
  refine ⟨⟨⟨_,part,sites.owns,rfl⟩,head,stream,nd,geo⟩,
    ⟨tape,fun _ _ lk => (swapSplit events).read (dir.read lk),?_,
      fun _ _ lk => (swapSplit events).read ((swapSplit dir).read lk),dir.sep⟩,sites.size.2⟩
  intro i m yes
  have mem : i ∈ eventHeap raw := by rwa [← Finmap.mem_keys,event_keys,List.mem_toFinset]
  apply events.sep i mem
  rw [dir.eq]
  exact Finmap.mem_union.mpr (.inl yes)

theorem Cleanup.finish_exact {q : Point} {side flip : Bool}
    (edit : PerturbedEdit I K side q L J G flip)
    (pre : Cleanup.Pending s frame phy m pool es raw I J K G)
    (dir : DirectoryAt s frame phy g es raw) (part : Split frame (eventHeap raw) base) :
    let events := collect raw []
    ∃ t, Cleanup.finish.Runs s t (Cleanup.cost m raw.length) s.size ∧
      Split t.heap (eventHeap events) base ∧
      (∃ f, Nonempty (QueueInput (queueMem t) events f phy)) ∧
      ScheduleOutput t phy pool es events I J K G L ∧
      t.size + raw.length + m = s.size + events.length := by
  obtain ⟨t,go,head,stream,nd,sz,fr,sched,small,nil,ptr⟩ := Cleanup.finish_runs edit pre
  have out : ScheduleOutput t phy pool es (collect raw []) I J K G L :=
    ⟨head,stream,nd,sched,small⟩
  exact ⟨t,go,pre.reclaimed out sz fr part,queue_ready pre out nil ptr fr dir,out,sz⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
