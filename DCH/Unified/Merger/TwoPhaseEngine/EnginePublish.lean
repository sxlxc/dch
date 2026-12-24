module
public import DCH.Unified.Merger.TwoPhaseEngine.EngineFeeds
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


open GuardWindowBridge Schedule DisjointCoreBack
open DisjointCoreTwoPhase.Engine
/-- Publication uses only the three saved heads. The backing heaps and
geometric interpretation are unchanged by the reverse worklist. -/
theorem Debris.transfer {s t : State} {dead divHeap frame phy tape : Heap} {raw : List Event}
    {pool : Finset Point} {es : Entries} {I J : Inputs} {K G : Finset Point} {retired : List SiteData}
    (data : Debris s dead divHeap frame phy tape retired pool es raw I J K G) (keep : Second.Direction.Keeps s t) :
    Debris t dead divHeap frame phy tape retired pool es raw I J K G := by
  obtain ⟨partition,keysD,sep,off,sites,head,stream,unique,geometry,dir⟩ := data
  refine ⟨partition,keysD,sep,off,?_,(keep _ (.inl rfl)).trans head,stream,unique,geometry,?_,
    dir.backing,dir.outside,dir.paths,dir.apart⟩
  · rw [keep _ (.inr (.inl rfl))];exact sites
  rw [keep _ (.inr (.inr rfl))];exact dir.records

namespace Publish
variable {S T : Finset Point} {H L : Finset Shortcut}
  {tab : CandidateTable T} {bands : List (SiteBand S T H)}
  {op : Opposite (K:=L) tab bands} {fresh : List (Bool × SiteData)}
  {s : State} {base divHeap frame dead phy tape : Heap} {raw : List Event} {pool : Finset Point}
  {es : Entries} {I J : Inputs} {K G : Finset Point} {xs : List Point}
  {p : Point} {b flip : Bool} {sta edit retired : List SiteData}

def program : Machine := .seq (port 27) load threadCleanup

structure Ready (s : State) (base divHeap frame : Heap) (I J : Inputs) (K G : Finset Point)
    (op : Opposite (K:=L) tab bands) (sta edit : List SiteData) (fresh : List (Bool × SiteData))
    (dead phy tape : Heap) (retired : List SiteData) (pool : Finset Point)
    (es : Entries) (raw : List Event) : Prop where
  retained : Retained s base (dead ∪ (Emit.eventHeap raw ∪ (divHeap ∪ frame))) sta
  data : Debris s dead divHeap frame phy tape retired pool es raw I J K G
  weave : Weaves op sta edit fresh
  follows : Follows (order s) fresh

structure Published (t : State) (out divHeap frame : Heap) (sta edit : List SiteData)
    (fresh : List (Bool × SiteData)) (events : List Event) (phy : Heap) (pool : Finset Point)
    (es : Entries) (I J : Inputs) (K G : Finset Point) (xs : List Point) : Prop where
  split : Split t.heap out (divHeap ∪ frame)
  partition : Split (divHeap ∪ frame) divHeap frame
  dividerKeys : divHeap.keys = (dividers events).toFinset
  keys : out.keys = (sta.flatMap SiteData.ids ++ edit.flatMap SiteData.ids ++
    events.map Event.slot).toFinset
  links : Links out (fresh.map Prod.snd)
  sites : ∀ z ∈ sta ++ edit, LinkedSite out z
  exactQueue : ExactQueue t out divHeap frame phy events
  schedule : ScheduleOutput t phy pool es events I J K G xs

theorem Published.queue {t out events}
    (pub : Published t out divHeap frame sta edit fresh events phy pool es I J K G xs) :
    ∃ g, Nonempty (QueueInput (queueMem t) events g phy) := by
  obtain ⟨_,q,_⟩ := pub.exactQueue
  exact ⟨_,⟨q⟩⟩

theorem Ready.publish (r : Ready s base divHeap frame I J K G op sta edit fresh dead phy tape retired pool es raw)
    (change : PerturbedEdit I K b p xs J G flip) (closed : ClosedFeed base s edit) :
    ∃ t out, program.Runs s t (11 + finalCost sta edit dead raw) s.size ∧
      Published t out divHeap frame sta edit fresh (Emit.collect raw []) phy pool es I J K G xs ∧
      dead.keys.card ≤ 5*retired.length ∧
      t.size + raw.length + dead.keys.card = s.size + (Emit.collect raw []).length := by
  obtain ⟨g,split,nd,keys,clean,left,right⟩ := r.retained.combine closed
  obtain ⟨one,bank,cursor⟩ := load_runs r.retained.head closed.head
  have data : Debris (ready s (order s)) dead divHeap frame phy tape retired pool es raw I J K G := by
    obtain ⟨partition,keysD,sep,off,sites,head,stream,unique,geometry,dir⟩ := r.data
    refine ⟨partition,keysD,sep,off,by rw [bank];exact sites,by rw [bank];exact head,stream,unique,geometry,?_⟩
    exact ⟨by rw [bank];exact dir.records,dir.backing,dir.outside,dir.paths,dir.apart⟩
  obtain ⟨t,out,two,_,part,domainD,domain,links,sites,queue,schedule,size,eq⟩ :=
    threadCleanup_runs change r.weave r.follows nd keys clean left right cursor split data
  exact ⟨t,out,(Routine.seq_runs (port 27) one two).mono le_rfl (max_le le_rfl le_rfl),
    ⟨part,r.data.partition,domainD,domain,links,sites,queue,schedule⟩,size,eq⟩

end Publish

end DCH.Unified.Merger.TwoPhaseEngine
