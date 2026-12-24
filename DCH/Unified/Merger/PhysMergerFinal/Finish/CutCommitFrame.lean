module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutCommit
public import DCH.Unified.Merger.PhysMergerFinal.Finish.WireAfterScrub
public import DCH.Unified.Merger.PhysMergerFinal.BackPrep.SiteBanks
public import DCH.Unified.Merger.PhysMergerFinal.Finish.StationaryCommit
import Mathlib.Tactic

/-! In the long case both windows are empty. Every old target therefore
survives the ticket queue and both slab releases, even if a bridge or
site has updated its fields. -/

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
  {job : Start.Work root I J K G u b flip p xs h f src out} {bg : Basis job}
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

open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {wire : WireStore} {post boxes : Heap} {ps : List Item} {jobs : List Job}

open Retiring
variable {low_ : Choice job false} {high_ : Choice job true} {g : Heap}
  {u' : Store (16+16) 10}

open BackChain (Preparation)
open BackPrep (FreshSites siteLinkHeap)
open Stationary (Assessed Tried)
open Shorten (Targets commitBoth commitTime)
variable {ls rs : Tip.Register} {beforeHeap joined : Heap} {q : Plan}
  {lane : Fin 16 → Word} {qs : List GuardWindow.Queue.Ticket} {rs' : List SearchResult}

theorem prep_grows {j : Fin 10} {d : Bool} {m : TieBookWrapper.Mem}
    (a : Preparation j d m) : m.heap.keys ⊆ a.output.heap.keys := by
  obtain ⟨_,split⟩ := a.heap_split
  rw [split.eq,Finmap.keys_union,a.input.initial.eq,Finmap.keys_union,Finmap.keys_union]
  simp only [RenewPrep.detached,RenewPrep.trimmed,updField_keys]
  exact Finset.subset_union_right

theorem idle_grows {slab : Slab.Plan} {h f g : Heap} {j : Fin 10}
    (ready : Slab.Ready slab h f) (done : Slab.Result slab j f g)
    (old : slab.old = []) (size : slab.w.size = 0) : h.keys ⊆ g.keys := by
  obtain ⟨b,k,cs,split,cuts,inv,_,_,plan⟩ := ready.retire
  obtain ⟨buf,eq,_,n,_⟩ := plan.scratch
  have none : cs = [] := List.map_eq_nil_iff.mp (cuts.trans old)
  have noTmp := Finset.card_eq_zero.mp (n.trans size)
  have same : k.keys = f.keys := by
    change slab.slice k = buf ∪ f at eq
    have keys := congrArg Finmap.keys eq
    simpa only [Slab.Plan.slice,updField_keys,Finmap.keys_union,noTmp,Finset.empty_union] using keys
  obtain ⟨_,written,ret⟩ := done.output
  rw [split.eq,Finmap.keys_union,inv.keys,none,ret,updField_keys,same]
  simpa using written.more

theorem leave_slabs (run : Joined q qs rs' joined)
    (lo : q.left.old = []) (emptyL : q.left.w.size = 0)
    (hi : q.right.old = []) (emptyR : q.right.w.size = 0) :
    q.frame.keys \ (q.events.map Event.slot).toFinset ⊆ joined.keys := by
  obtain ⟨_,l,r,cut,_,_,_,_,rfl⟩ := run.rows
  obtain ⟨_,_,bridge,ready,⟨_,_,left,second,right⟩⟩ := cut.rows
  obtain ⟨_,_,drain,_,_,_,_,ins⟩ := bridge.rows
  rw [siteHeap,Segment.domain,Segment.domain,←drain.domain]
  apply Finset.Subset.trans _ (idle_grows second right hi emptyR)
  apply Finset.Subset.trans _ (idle_grows ready.left left lo emptyL)
  rw [ins.keys]
  exact Finset.subset_union_right

theorem WiredBatch.kept_after_join
    (wire_ : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩)
    (west : FreshSites q.west) (east : FreshSites q.east)
    (frame : q.frame = siteLinkHeap west east pair.r.output.heap)
    (order : q.events = emitted events)
    (lo : pair.l.plan = q.left) (hi : pair.r.plan = q.right)
    (chosenL : Chosen ls rs beforeHeap low_) (chosenR : Chosen ls rs beforeHeap high_)
    (run : Joined q qs rs' joined) (missL : ls 5 = .nil) (missR : rs 5 = .nil) :
    bg.ext.keys ⊆ joined.keys := by
  have empty (d : Bool) : toRetire b d ls rs = [] := by simp [toRetire,Tip.picked,missL,missR]
  have l := chosenL.idle (empty false)
  have r := chosenR.idle (empty true)
  obtain ⟨_,lw,lold,_⟩ := pair.left.plan
  obtain ⟨_,rw',rold,_⟩ := pair.right.plan
  apply Finset.Subset.trans _ (leave_slabs run (by erw [←lo,lold,l];rfl) (by erw [←lo,lw,l];rfl)
    (by erw [←hi,rold,r];rfl) (by erw [←hi,rw',r];rfl))
  rw [order,frame,BackPrep.siteLinkHeap_keys]
  intro i m
  apply Finset.mem_sdiff.mpr
  constructor
  · apply prep_grows pair.r
    apply prep_grows pair.l
    have inside : i ∈ g := Finmap.mem_keys.mp (wire_.scrub.batch.keys.symm ▸ m)
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp inside
    exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (wire_.inc _ _ rd))
  intro slot
  have ev : i ∈ CrossingWire.eventHeap (emitted events) := by
    rwa [←Finmap.mem_keys,CrossingWire.eventHeap_keys]
  exact wire_.scrub.after_.separate _ ev
    (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (wire_.scrub.batch.keys.symm ▸ m))))))

theorem WiredBatch.alive
    (wire_ : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg) :
    Shorten.Targets job bg.ext := by
  have keep : limbs job b ⊆ bg.ext.keys := by
    rw [←wire_.scrub.batch.keys]
    cases b
    · exact wire_.scrub.batch.west.view.live
    exact wire_.scrub.batch.east.view.live
  refine ⟨fun _ m => keep (limb_loc m List.mem_cons_self),?_⟩
  intro c m i n
  obtain ⟨z,mz,ad,l,r⟩ := job.post.model.cuts b c m
  exact keep (limb_cut (c:=z) mz (by simpa only [Cut.ids,ad,l,r] using n))

theorem WiredBatch.commit
    (wire_ : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (old : SpineFront.HistoricalTips job.x I K b) (left : Assessed job false ls) (right : Assessed job true rs)
    (pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩)
    (west : FreshSites q.west) (east : FreshSites q.east)
    (frame : q.frame = siteLinkHeap west east pair.r.output.heap)
    (order : q.events = emitted events)
    (lo : pair.l.plan = q.left) (hi : pair.r.plan = q.right)
    (chosenL : Chosen ls rs beforeHeap low_) (chosenR : Chosen ls rs beforeHeap high_)
    (run : Joined q qs rs' joined) :
    ∃ k dst, commitBoth.Runs (Banks.store ls rs joined) (Banks.store ls rs dst)
      commitTime joined.keys.card ∧ Tried job false joined ⟨ls,k⟩ ∧ Tried job true k ⟨rs,dst⟩ ∧
      (ls 0 = .nil ∨ rs 0 = .nil) ∧ dst.keys = joined.keys := by
  apply Stationary.commitBoth_runs old left right
  intro missL missR
  have keep := wire_.kept_after_join pair west east frame order lo hi chosenL chosenR run missL missR
  have alive := wire_.alive
  exact ⟨fun _ m => keep (alive.1 _ m),fun _ m _ n => keep (alive.2 _ m _ n)⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
