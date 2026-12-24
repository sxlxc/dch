module
public import DCH.Unified.Merger.TwoPhaseEngine.ExactQueue
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


open CutList DCH.Unified.JoinDelete
open GuardWindowBridge Schedule DisjointCoreBack
open DisjointCoreTwoPhase.Engine
variable {g h frame : Heap} {sta edit : List SiteData} {z : SiteData}

variable {s : State} {dead divHeap phy tape : Heap} {raw : List Event} {pool : Finset Point}
  {es : Entries} {I J : Inputs} {K G : Finset Point} {xs : List Point}
  {p : Point} {b flip : Bool} {retired : List SiteData}

open SpineCore.Init
variable {S T : Finset Point} {H L : Finset Shortcut}
  {other : CandidateTable T} {bands : List (SiteBand S T H)}
  {op : Opposite (K:=L) other bands} {rows : List (Bool × SiteData)} {d : Bool}

def threadCleanup : Machine := .seq (port 27) threadSpineRoutine Cleanup.finish

def finalCost (sta edit : List SiteData) (dead : Heap) (raw : List Event) :=
  32*(sta.length+edit.length)+7+Cleanup.cost dead.keys.card raw.length

private theorem headers (zs : List SiteData) :
    (zs.map SiteData.addr).Sublist (zs.flatMap SiteData.ids) := by
  induction zs with
  | nil => exact .slnil
  | cons z zs ih =>
    rw [List.map_cons,List.flatMap_cons]
    exact (List.Sublist.cons_cons _ (ih.trans (List.sublist_append_right _ _)) :
      (z.addr :: _).Sublist (z.addr :: (z.ids.tail ++ _)))

/-- Thread both feeds before cleanup. Only archive cells and compacted
events remain outside the caller's frame, including for empty feeds. -/
theorem threadCleanup_runs {report root : Word} (change : PerturbedEdit I K b p xs J G flip)
    (weave : Weaves op sta edit rows) (steps : Follows d rows)
    (nd : ((sta ++ edit).flatMap SiteData.ids).Nodup)
    (keys : g.keys = ((sta ++ edit).flatMap SiteData.ids).toFinset)
    (clean : ∀ z ∈ sta ++ edit, Clean g z)
    (l : Feed g (changes sta edit) sta) (r : Feed g (changes sta edit) edit)
    (cursor : At (queueMem s) none (pick d sta edit) (pick (!d) sta edit) report root)
    (sp : Split s.heap g (dead ∪ (Emit.eventHeap raw ∪ (divHeap ∪ frame))))
    (data : Debris s dead divHeap frame phy tape retired pool es raw I J K G) :
    let events := Emit.collect raw []
    let k := finalCost sta edit dead raw
    ∃ t out, threadCleanup.Runs s t k s.size ∧ Hardware.Audited threadCleanup s t k s.size ∧
      Split t.heap out (divHeap ∪ frame) ∧ divHeap.keys = (dividers events).toFinset ∧
      out.keys = (sta.flatMap SiteData.ids ++ edit.flatMap SiteData.ids ++
        events.map Event.slot).toFinset ∧
      Links out (rows.map Prod.snd) ∧ (∀ z ∈ sta ++ edit, LinkedSite out z) ∧
      ExactQueue t out divHeap frame phy events ∧
      ScheduleOutput t phy pool es events I J K G xs ∧
      dead.keys.card ≤ 5*retired.length ∧
      t.size + raw.length + dead.keys.card = s.size + events.length := by
  intro events k
  obtain ⟨y,h,run,_,split,domain,mask,links,away,bank⟩ :=
    threadSpine_runs weave steps ((headers _).nodup nd) l r sp cursor
  obtain ⟨pre,dir,part,bound⟩ := data.pending bank split
  obtain ⟨t,finish,head,stream,unique,size,fr,sched,small,nil,ptr⟩ := Cleanup.finish_runs change pre
  have out : ScheduleOutput t phy pool es events I J K G xs := ⟨head,stream,unique,sched,small⟩
  have last := pre.reclaimed out size fr part
  have off := (rows_disjoint_union_right.mp (rows_disjoint_union_right.mp split.sep).2).2
  have keep : CertRefine.Seed.Contains h (Emit.eventHeap events ∪ h) := by
    have sep := (rows_disjoint_union_right.mp last.sep).1
    exact fun _ _ lk => (swapSplit (show Split (Emit.eventHeap events ∪ h) _ _ from
      ⟨rfl,sep⟩)).read lk
  have call : threadCleanup.Runs s t k s.size :=
    (Routine.seq_runs (port 27) run finish).mono (by unfold k finalCost; omega)
      (max_le le_rfl run.output_size)
  have same : y.size = s.size := by rw [Store.size,split.size,domain,Store.size,sp.size]
  rw [same] at size
  obtain ⟨post,exactKeys⟩ := archive_split last off (domain.trans keys)
  have domain : divHeap.keys = (dividers events).toFinset := by
    rw [data.dividerKeys]
    ext i
    exact List.mem_toFinset.trans ((Emit.collect_dividers data.stream out.stream i).symm.trans
      List.mem_toFinset.symm)
  have queue := exact_queue pre out nil ptr fr dir data.directory.backing post data.partition.sep domain
  exact ⟨t,_,call,Hardware.audited call,post,domain,exactKeys,links.mono keep,
    fun z m => (linked_site (clean z m) m nd mask away).mono keep,queue,out,bound,size⟩

end DCH.Unified.Merger.TwoPhaseEngine
