module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CommittedCore
public import DCH.Unified.Merger.PhysMergerFinal.Finish.JoinAfter
public import DCH.Unified.Merger.PhysMergerFinal.Finish.StationaryCommit
import Mathlib.Tactic

/-! The scrubbed join protects the exterior frame, old pivot, and the pre-link required to finish the hull commit. -/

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

open TieBookWrapper (Row)
variable {i : ℕ} {v : Loc} {d : Bool} {tab : IncidentTable}
  {x : Data} {cs : List Cut} {r : Row} {k : Heap} {idx : IncidentRec}

open GuardWindow
open LocalSearch (Clipped Fence)
open CrossingWire (restrictRows restrictRows_lookup QueueRows)
open SymbolicBridgeSearch (SymSepRow TaggedPointRow)
variable {finalHeap phy : Heap} {e : Event} {ys : List Event}

open ArchivePath (Walk)
open BackPrep (FreshSites siteLinkHeap)
open CrossingWire (sideSites)
variable {first : First a target elapsed τ} {sta change : List SiteData}
  {l r' : DisjointCoreBack.Segment}
  {west : low_.Input} {east : high_.Input} {lane : Fin 16 → Word}

open BackChain (Preparation)
open RenewPrep (laneTail)
variable {w : FreshSites l} {e' : FreshSites r'}

variable {plan : Plan} {win : Hull.Window} {qs : List GuardWindow.Queue.Ticket} {rs : List SearchResult}

variable {beforeHeap : Heap} {ls rt : Tip.Register} {c : Cut} {z : Choice job d}
  {pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩}


open Stationary (Assessed)

theorem CleanJoin.keys {a : Join plan} (run : CleanJoin job ls rt plan a) :
    a.t.heap.keys = run.old.keys := by
  rw [run.finalHeap,siteHeap,Segment.domain,Segment.domain,run.wash.edit.keys,run.scrubbed.keys]

theorem CleanJoin.ninth {a : Join plan} (run : CleanJoin job ls rt plan a) :
    ∀ i ∈ job.data.all.map Loc.addr, ∀ n,
      Hull.Field run.old i 9 (.ptr n) → Hull.Field a.t.heap i 9 (.ptr n) := by
  rw [run.finalHeap,siteHeap]
  rintro i m n ⟨_,lk,eq⟩
  apply ((ninth_segment run.west (j:=4) (by decide)).trans
    (ninth_segment run.east (j:=5) (by decide))) i n
  obtain ⟨_,rd,same⟩ := run.scrubbed.read _ _ lk
  refine ⟨_,(run.wash.lane i m).trans rd,(same 9).trans ((ite_eq_right ?_).trans eq)⟩
  exact fun yes => (by decide : (9 : Fin 10) ∉ siteFields true) yes.2.1

theorem CleanJoin.grows {a : Join plan} (run : CleanJoin job ls rt plan a)
    (lo : plan.left.old = []) (emptyL : plan.left.w.size = 0)
    (hi : plan.right.old = []) (emptyR : plan.right.w.size = 0) :
    plan.frame.keys \ (plan.events.map Event.slot).toFinset ⊆ a.t.heap.keys := by
  obtain ⟨_,_,bridge,ready,⟨_,_,left,second,right⟩⟩ := run.rebuilt.rows
  obtain ⟨_,_,drain,_,_,_,_,ins⟩ := bridge.rows
  rw [run.keys,←drain.domain]
  apply Finset.Subset.trans _ (idle_grows second right hi emptyR)
  apply Finset.Subset.trans _ (idle_grows ready.left left lo emptyL)
  rw [ins.keys]
  exact Finset.subset_union_right

theorem WiredBatch.cleaned_core
    (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (points : HullRead job win)
    (pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩)
    (w₀ : Fresh archive ps b false sta change wire w)
    (e₀ : Fresh archive ps b true sta change wire e')
    (prep : Prepared (proposal job events div jobs pair w e' win))
    (old : SpineFront.HistoricalTips job.x I K b) (left : Assessed job false ls) (right : Assessed job true rt)
    (chosenL : Chosen ls rt beforeHeap low_) (chosenR : Chosen ls rt beforeHeap high_)
    {joined : Join (proposal job events div jobs pair w e' win)}
    (run : CleanJoin job ls rt (proposal job events div jobs pair w e' win) joined) :
    let plan := proposal job events div jobs pair w e' win
    ∃ dst core, Repair.Transition flip win.pre (Repair.memo ls rt) joined.t.heap dst ∧
      Tracks plan.x (installed plan.jumps plan.jobs) core ∧
      ∃ more, Split dst core more ∧ Hull.Boxes f more plan.jobs := by
  intro plan
  have keep (missL : ls 5 = .nil) (missR : rt 5 = .nil) : bg.ext.keys ⊆ joined.t.heap.keys := by
    have empty (d : Bool) : toRetire b d ls rt = [] := by simp [toRetire,Tip.picked,missL,missR]
    have leftEmpty := chosenL.idle (empty false)
    have rightEmpty := chosenR.idle (empty true)
    obtain ⟨_,lw,lold,_⟩ := pair.left.plan
    obtain ⟨_,rw',rold,_⟩ := pair.right.plan
    apply Finset.Subset.trans _ (run.grows (by erw [lold,leftEmpty];rfl) (by erw [lw,leftEmpty];rfl)
      (by erw [rold,rightEmpty];rfl) (by erw [rw',rightEmpty];rfl))
    rw [proposal,BackPrep.siteLinkHeap_keys]
    intro i m
    refine Finset.mem_sdiff.mpr ⟨prep_grows pair.r (prep_grows pair.l
      (Finmap.mem_keys.mpr (a.ext_in (Finmap.mem_keys.mp m)))),?_⟩
    intro slot
    have ev : i ∈ CrossingWire.eventHeap (emitted events) := by
      rwa [←Finmap.mem_keys,CrossingWire.eventHeap_keys]
    exact a.scrub.after_.separate _ ev
      (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (a.scrub.batch.keys.symm ▸ m))))))
  have alive := a.alive
  obtain ⟨l,r,go,lo,hi,_⟩ := Stationary.commitBoth_runs (g:=joined.t.heap) old left right
    (fun ml mr => ⟨fun _ m => keep ml mr (alive.1 _ m),fun _ m _ n => keep ml mr (alive.2 _ m _ n)⟩)
  have same (i) (m : Watch plan f i) : joined.t.heap.lookup i = run.old.lookup i := by
    rw [run.finalHeap,siteHeap,(run.away i m).2.keep,(run.away i m).1.keep,run.wash.frame i m]
    exact run.scrubbed.watch a actual edit (prep.marked m)
  obtain ⟨ready,core,tracks,more⟩ := a.after_tips actual edit points pair w₀ e₀ prep run.rebuilt lo hi
    same (run.ninth _ points.pre _) run.keys
  exact ⟨_,_,⟨_,_,Repair.exec go,ready,rfl⟩,tracks,more⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
