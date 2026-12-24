module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.QueueReturn
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Certification
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open GuardWindowBridge Schedule PerturbCmp Filter DisjointCoreBack
open Engine

structure Clean (h : Heap) (z : SiteData) : Prop where
  header : ∃ p q, h.lookup z.addr = some (siteRow z p q)
  low : h.lookup z.lo.addr = some (boundRow z.lo)
  high : h.lookup z.hi.addr = some (boundRow z.hi)
  lines : ∀ l, l ∈ z.lo.line ∨ l ∈ z.hi.line → h.lookup l.addr = some (lineRow l)
  tree : Seed.Contains z.storage h
  suspended : z.closed = true ∧ ∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage

theorem Clean.transient {h : Heap} {z : SiteData} (c : Clean h z) :
    ∃ r, h.lookup z.addr = some r ∧ r 7 = .nil ∧ r 8 = .nil ∧ r 9 = .nil := by
  obtain ⟨p,q,lk⟩ := c.header
  exact ⟨_,lk,rfl,rfl,rfl⟩

theorem Clean.move {h f : Heap} {z : SiteData} (c : Clean h z)
    (keep : ∀ i ∈ z.ids, f.lookup i = h.lookup i) : Clean f z := by
  obtain ⟨p,q,lk⟩ := c.header
  refine ⟨⟨p,q,(keep _ (by simp [SiteData.ids])).trans lk⟩,
    (keep _ (by simp [SiteData.ids])).trans c.low,
    (keep _ (by simp [SiteData.ids])).trans c.high,?_,?_,c.suspended⟩
  · intro l m
    refine (keep _ ?_).trans (c.lines _ m)
    rcases m with a|b
    · rw [SiteData.ids,show z.lo.line = some l from a];simp
    rw [SiteData.ids,show z.hi.line = some l from b];simp
  intro i r read
  refine (keep _ ?_).trans (c.tree i r read)
  exact List.mem_append_right _ (Finset.mem_toList.mpr
    (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some read)))

structure TwoPhaseOutput (t : State) (τ : Params) (A B : List Point) (U V : Finset Shortcut)
    (newLeftSites newRightSites : List SiteData) (events : List Event)
    (I J : Inputs) (K G : Finset Point) (L : List Point) : Prop where
  left : Certified τ A B V newLeftSites
  right : Certified τ B A U newRightSites
  archive : ∀ z ∈ newLeftSites ++ newRightSites, Clean t.heap z
  queue : ∃ f phy, Nonempty (QueueInput (queueMem t) events f phy)
  schedule : ∀ᶠ u in levels, ScheduleAt events u (painted u I K) (painted u J G)
  small : events.length ≤ 2*L.length+12

theorem Cleanup.finish_output {s : State} {frame phy g : Heap} {m : ℕ} {raw : List Event}
    {pool : Finset Point} {es : Entries} {I J : Inputs} {K G : Finset Point} {L : List Point}
    {q : Point} {side flip : Bool} {τ : Params} {A B : List Point} {U V : Finset Shortcut}
    {xs ys : List SiteData} (edit : PerturbedEdit I K side q L J G flip)
    (pre : Cleanup.Pending s frame phy m pool es raw I J K G)
    (dir : DirectoryAt s frame phy g es raw)
    (left : Archive.Publication τ A B V xs) (right : Archive.Publication τ B A U ys)
    (ready : ∀ z ∈ xs ++ ys, Clean frame z ∧ List.Disjoint z.ids (raw.map Event.slot)) :
    let events := Emit.collect raw []
    ∃ t, Cleanup.finish.Runs s t (Cleanup.cost m raw.length) s.size ∧
      TwoPhaseOutput t τ A B U V xs ys events I J K G L ∧
      t.size + raw.length + m = s.size + events.length := by
  obtain ⟨t,go,head,stream,nd,sz,fr,sched,small,nil,ptr⟩ := Cleanup.finish_runs edit pre
  have out : ScheduleOutput t phy pool es (Emit.collect raw []) I J K G L :=
    ⟨head,stream,nd,sched,small⟩
  obtain ⟨f,queue⟩ := queue_ready pre out nil ptr fr dir
  refine ⟨t,go,⟨left.certified,right.certified,?_,⟨f,phy,queue⟩,sched,small⟩,sz⟩
  intro z mem
  obtain ⟨clean,apart⟩ := ready z mem
  exact clean.move fun i m => fr i (apart m)

end DCH.Unified.Merger.DisjointCoreTwoPhase
