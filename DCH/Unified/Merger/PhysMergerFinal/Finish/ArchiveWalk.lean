module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Carrier
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

open ArchivePath (Walk)
open SpineCore.Init (ptr Feed)
variable {first : First a target elapsed τ} {g base : Heap} {ys zs : List SiteData}

theorem feed_walk {updates : List Patch} (src : Feed base updates zs)
    (mask : Mask base g updates) (keep : Contains g archive) :
    Walk archive 1 (zs.map SiteData.addr) := by
  induction zs with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨_,read⟩ := src.1.row
    obtain ⟨_,rd,same⟩ := mask.read read
    exact ⟨⟨_,keep _ _ rd,same 1 (by decide)⟩,ih src.2⟩

theorem address_list (zs : List SiteData) :
    (zs.map SiteData.addr).Sublist (zs.flatMap SiteData.ids) := by
  induction zs with
  | nil => exact .slnil
  | cons z zs ih =>
    rw [List.map_cons,List.flatMap_cons]
    exact (List.Sublist.cons_cons _ (ih.trans (List.sublist_append_right _ _)) :
      (z.addr :: _).Sublist (z.addr :: (z.ids.tail ++ _)))

theorem deterministic {N : ℕ} {code : Routine N 10} {t v u : Store N 10}
    {k n a b : ℕ} (x : code.Runs t v k a) (y : code.Runs t u n b) : v = u := by
  obtain ⟨_,eq,one,_⟩ := x.call
  obtain ⟨_,other,two,_⟩ := y.call
  exact eq.symm.trans ((congrArg code.memory (one.unique two).1).trans other)

theorem archives (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div)
    (geo : ∀ᶠ σ in levels, Emit.Occurrences events σ (painted σ I K) (painted σ J G))
    (pass : Passage first s y events div initial final work) :
    let z := pass.result
    ∃ g, Split z.heap (Emit.eventHeap (emitted events)) g ∧
      g.keys = ((z.sta ++ z.edit).flatMap SiteData.ids).toFinset ∧
      ((z.sta ++ z.edit).flatMap SiteData.ids).Nodup ∧
      Walk g 1 (z.sta.map SiteData.addr) ∧ Walk g 1 (z.edit.map SiteData.addr) := by
  intro z
  have data := Reverse.debris pass.taken.shelf (Second.Direction.Keeps.trans z.sw.keep (show Second.Direction.Keeps z.original z.t from
    fun i _ => congrFun z.normal.saved_eq i)) search.stream geo
  have left := Reverse.cleared.retained z.normal.left
  have right := Reverse.cleared.closed z.normal.right
  obtain ⟨block,sp,nd,keys,_,l,r⟩ := left.combine right
  obtain ⟨one,bank,cur⟩ := Publish.load_runs left.head right.head
  have follows : Follows (Publish.order (Reverse.cleared z.t)) z.fresh := by
    rw [Reverse.cleared.order];exact z.follows
  obtain ⟨stage,g,run,_,split,domain,mask,_,_,reg⟩ := threadSpine_runs z.weave.1 follows
    ((address_list _).nodup nd) l r (t:=Publish.ready (Reverse.cleared z.t)
      (Publish.order (Reverse.cleared z.t))) sp cur
  obtain ⟨pre,_,part,_⟩ := data.pending (reg.trans bank) split
  obtain ⟨v,finish,_,stream,nd',sz,fr,_,_,_,_⟩ := Cleanup.finish_runs edit pre
  have go := Routine.seq_runs (port 27) (Reverse.clearLists_runs z.t)
    (Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) run finish))
  have same : v = y := deterministic (code:=Reverse.publish) go z.posting
  subst v
  have done := pre.reclaimed z.published.schedule sz fr part
  have off := (rows_disjoint_union_right.mp (rows_disjoint_union_right.mp split.sep).2).2
  obtain ⟨post,_⟩ := archive_split done off (domain.trans keys)
  have u := swapSplit post
  have v := swapSplit z.published.split
  have eq : z.heap = Emit.eventHeap (emitted events) ∪ g := by
    apply Finmap.ext_lookup
    intro i
    by_cases m : i ∈ div ∪ (job.ext ∪ f)
    · rw [emitted,Finmap.lookup_eq_none.mpr (v.sep _ m),Finmap.lookup_eq_none.mpr (u.sep _ m)]
    have r := v.eq.symm.trans u.eq
    simpa only [Finmap.lookup_union_right m,emitted] using congrArg (fun h : Heap => h.lookup i) r
  exact ⟨g,⟨eq,(rows_disjoint_union_right.mp done.sep).1⟩,domain.trans keys,nd,
    feed_walk l mask (fun _ _ h => h),feed_walk r mask (fun _ _ h => h)⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
