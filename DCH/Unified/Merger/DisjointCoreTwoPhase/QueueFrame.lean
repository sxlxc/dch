module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.QueueKeys
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open GuardWindowBridge Schedule PerturbCmp Filter DisjointCoreBack
namespace Emit

variable {s t : State} {frame phy g : Heap} {m : ℕ} {raw : List Event}
    {pool : Finset Point} {es : Entries} {I J : Inputs} {K G : Finset Point} {L : List Point}

theorem queue_frame (pre : Cleanup.Pending s frame phy m pool es raw I J K G)
    (out : Engine.ScheduleOutput t phy pool es (collect raw []) I J K G L)
    (unchanged : ∀ i ∉ raw.map Event.slot, t.heap.lookup i = frame.lookup i)
    (inc : Seed.Contains g frame) (apart : ∀ i ∈ raw.map Event.slot, i ∉ g)
    (sub : Seed.Contains phy frame) (sep : g.Disjoint phy) :
    ∃ f, Split t.heap g f ∧ Seed.Contains phy f ∧ LocalSearch.Stream f phy pool es (collect raw []) ∧
      (dividers (collect raw [])).Nodup := by
  have preserved {i} (m : i ∈ phy) : i ∉ raw.map Event.slot := by
    intro hit
    obtain ⟨e,a,rfl⟩ := List.mem_map.mp hit
    exact (stream_keys pre.src e a).2.2 m
  have lift : Seed.Contains g t.heap := by
    intro i r lk
    rw [unchanged i (fun a => apart i a (Finmap.mem_of_lookup_eq_some lk))]
    exact inc _ _ lk
  obtain ⟨f,sp,_⟩ := DisjointCoreFront.separate lift
  obtain ⟨τ,geo⟩ := pre.geom.exists
  obtain ⟨fn,_,_,_,_,rev,coh,_⟩ := geo.rows
  have ord := (order_collect (ys:=[]) fn rev (by simp) (by simp) (by simpa using coh)).1
  refine ⟨f,sp,?_,out.stream.move ?_,divider_order out.stream ord⟩
  · intro i r lk
    have h := Finmap.mem_of_lookup_eq_some lk
    have rd := sub _ _ lk
    rw [← unchanged i (preserved h),sp.eq,Finmap.lookup_union_right (fun a => sep i a h)] at rd
    exact rd
  intro i a
  obtain ⟨e,b,rfl⟩ := List.mem_map.mp a
  obtain ⟨d,c,_,_,eq⟩ := origin b
  rw [List.append_nil] at c
  rw [sp.eq,Finmap.lookup_union_right (eq ▸ apart _ (List.mem_map.mpr ⟨d,c,rfl⟩))]

end Emit

end DCH.Unified.Merger.DisjointCoreTwoPhase
