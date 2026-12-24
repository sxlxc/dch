module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationMount
public import DCH.Unified.Merger.PhysMergerFinal.Finish.StationaryCommit
import Mathlib.Tactic

/-! The physical post-join stage factors as two tip changes followed by detachment of the old pivot. -/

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

variable {first : First a target elapsed τ}

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Context q} {c : Block.Records q ctx}
namespace Body
variable (a' : Body q c)



open Stationary (Assessed)
open BackPrep (siteLinkHeap)

theorem shorten_exact (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) :
    ∃ l r, Stationary.Tried job false a'.join.t.heap ⟨q.selected.ls,l⟩ ∧
      Stationary.Tried job true l ⟨q.selected.rs,r⟩ ∧
      a'.dst = detached flip (u p) r := by
  obtain ⟨lo,hi,lane,pair,w,e,wl,er,dis,win,read⟩ := c
  have l : lo = _ := a'.left
  have r : hi = _ := a'.right
  subst lo hi
  let c : Block.Records q ctx := ⟨_,_,lane,pair,w,e,wl,er,dis,win,read⟩
  have batch := ctx.batch
  have route := q.selected.choice
  have run : CleanJoin job q.selected.ls q.selected.rs c.plan a'.join := a'.run
  have keep (missL : q.selected.ls 5 = .nil) (missR : q.selected.rs 5 = .nil) :
      ctx.bg.ext.keys ⊆ a'.join.t.heap.keys := by
    have empty (d : Bool) : toRetire b d q.selected.ls q.selected.rs = [] := by
      simp [toRetire,Tip.picked,missL,missR]
    have low := route.west_.idle (empty false)
    have high := route.east_.idle (empty true)
    obtain ⟨_,lw,lold,_⟩ := pair.left.plan
    obtain ⟨_,rw',rold,_⟩ := pair.right.plan
    apply Finset.Subset.trans _ (run.grows (by erw [lold,low];rfl) (by erw [lw,low];rfl)
      (by erw [rold,high];rfl) (by erw [rw',high];rfl))
    change ctx.bg.ext.keys ⊆ (BackPrep.siteLinkHeap w e pair.r.output.heap).keys \
      ((emitted events).map Event.slot).toFinset
    rw [BackPrep.siteLinkHeap_keys]
    intro i m
    refine Finset.mem_sdiff.mpr ⟨prep_grows pair.r (prep_grows pair.l
      (Finmap.mem_keys.mpr (batch.ext_in (Finmap.mem_keys.mp m)))),?_⟩
    intro slot
    have ev : i ∈ CrossingWire.eventHeap (emitted events) := by
      rwa [←Finmap.mem_keys,CrossingWire.eventHeap_keys]
    exact batch.scrub.after_.separate _ ev
      (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (batch.scrub.batch.keys.symm ▸ m))))))
  have alive := batch.alive
  obtain ⟨l,r,go,lo,hi,_⟩ := Stationary.commitBoth_runs (g:=a'.join.t.heap) old route.lo route.hi
    (fun ml mr => ⟨fun _ m => keep ml mr (alive.1 _ m),fun _ m _ n => keep ml mr (alive.2 _ m _ n)⟩)
  refine ⟨_,_,lo,hi,?_⟩
  obtain ⟨dst,i,exec,ptr,eq⟩ := a'.transition
  have heaps : dst = r := congrArg Store.heap (deterministic exec (Repair.exec go))
  rw [eq,heaps]
  by_cases fl : flip = true
  case neg => simp [detached,fl]
  have same (i) (m : Watch c.plan f i) : a'.join.t.heap.lookup i = run.old.lookup i := by
    rw [run.finalHeap,siteHeap,(run.away i m).2.keep,(run.away i m).1.keep,run.wash.frame i m]
    exact run.scrubbed.watch batch actual edit (a'.prepared.marked m)
  obtain ⟨ready,_⟩ := batch.after_tips actual edit read pair wl er a'.prepared run.rebuilt lo hi
    same (run.ninth _ read.pre _) run.keys
  obtain ⟨_,one,a⟩ := (ptr fl).1
  obtain ⟨_,two,t⟩ := (ready fl).1
  change r.lookup win.pre = _ at two
  change dst.lookup win.pre = _ at one
  rw [heaps] at one
  cases Option.some.inj (one.symm.trans two)
  rw [Word.ptr.inj (a.symm.trans t)]

theorem shorten (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) :
    ∃ l r, Stationary.Tried job false a'.join.t.heap l ∧ Stationary.Tried job true l.heap r ∧
      a'.dst = detached flip (u p) r.heap := by
  obtain ⟨l,r,left,right,eq⟩ := a'.shorten_exact actual edit old
  exact ⟨⟨q.selected.ls,l⟩,⟨q.selected.rs,r⟩,left,right,eq⟩

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
