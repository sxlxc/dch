module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossingBack
import Mathlib.Tactic

/-! The thread pass leaves the two normalized predecessor chains intact. -/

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

theorem archives_back (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div)
    (geo : ∀ᶠ σ in levels, Emit.Occurrences events σ (painted σ I K) (painted σ J G))
    (pass : Passage first s y events div initial final work)
    (image : Split pass.result.heap (CrossingWire.eventHeap (emitted events)) archive) :
    let z := pass.result
    Walk archive 0 (z.sta.map SiteData.addr).reverse ∧
    Walk archive 0 (z.edit.map SiteData.addr).reverse := by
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

  have split' : Split z.heap (Emit.eventHeap (emitted events)) g :=
    ⟨eq,(rows_disjoint_union_right.mp done.sep).1⟩
  rw [heap_eq] at split'
  obtain rfl := same_right image split'
  have lift (vs : List SiteData) (sub : vs ⊆ (z.sta ++ z.edit))
      (pred : Normal.Predecessors z.t.heap .nil (vs.map SiteData.addr)) :
      Walk archive 0 (vs.map SiteData.addr).reverse := by
    apply reverse_walk
    apply pred.transfer
    intro i m r lk
    have live : i ∈ block := by
      rw [← Finmap.mem_keys,keys,List.mem_toFinset]
      exact (address_list _).subset (List.map_subset _ sub m)
    have rd : block.lookup i = some r := by
      have src : (Reverse.cleared z.t).heap.lookup i = some r := lk
      rw [sp.eq,Finmap.lookup_union_left live] at src
      exact src
    obtain ⟨_,read,fields⟩ := mask.read rd
    exact ⟨_,read,fields 0 (by decide)⟩
  exact ⟨lift _ (List.subset_append_left ..) z.normal.sta_prev,
    lift _ (List.subset_append_right ..) z.normal.edit_prev⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
