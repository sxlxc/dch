module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FreeJoin
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinBridge
public import DCH.Unified.Merger.PhysMergerFinal.Finish.StationaryCommit
import Mathlib.Tactic

/-! The last shortcut operation can clear a locator field, but cannot fill
a vacant cache. Carry this fact through detachment and hull publication. -/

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


open Indexing
open HitBalance (edge)
variable {σ : Loc → Loc} {keep : Bool → List SiteData}

namespace Vacant

theorem write (m : At g v) (i : ℕ) : At (updField g (some i) 7 .nil) v := by
  by_cases eq : v.cache = i
  · subst i
    obtain ⟨_,lk,_⟩ := m
    exact ⟨_,updField_lookup_self _ _ lk,Function.update_self ..⟩
  exact Hull.Field.keep (show Hull.Field g v.cache 7 .nil from m) (.inl eq)

theorem install (m : At g v) (d : Bool) (c : Cut) (q : Loc) :
    At (Shorten.installed g d c q) v := by
  unfold Shorten.installed
  apply write
  apply poke _ _ _ _ (by cases d <;> decide)
  unfold At
  by_cases eq : v.cache = (tip d c).cache
  · rw [eq,Finmap.lookup_insert]
    exact ⟨_,rfl,rfl⟩
  rw [Finmap.lookup_insert_of_ne _ eq]
  exact m

theorem tried {out' : Tip.Scratch} (m : At g v) (t : Stationary.Tried job d g out') :
    At out'.heap v := by
  rcases t.1.1 with e|⟨i,eq⟩
  · rwa [t.2.2.1 e]
  obtain ⟨c,l,r,q,_,_,_,_,_,_,_,_,shape⟩ := t.2.2.2 i eq
  rw [shape]
  split
  · exact install m _ _ _
  exact m

theorem detach (m : At g v) (flip : Bool) (i : ℕ) :
    At (detached flip i g) v := by
  cases flip
  · exact m
  exact poke (poke m (some i) 8 .nil (by decide)) (some i) 9 .nil (by decide)

theorem commit {dst : Heap} (m : At g v)
    (old : SpineFront.HistoricalTips job.x I K b) (left : Stationary.Assessed job false ls) (right : Stationary.Assessed job true rt)
    (alive : ls 5 = .nil → rt 5 = .nil → Shorten.Targets job g)
    (run : Repair.Transition flip i (Repair.memo ls rt) g dst) :
    At dst v := by
  obtain ⟨k,dst',go,lo,hi,_⟩ := Stationary.commitBoth_runs old left right alive
  obtain ⟨w,i,actual,_,rfl⟩ := run
  have eq : w = dst' := congrArg Store.heap (deterministic actual (Repair.exec go))
  rw [eq]
  exact detach (tried (tried m lo) hi) _ _

theorem publish {left right core dst other : Heap} {D : Directory}
    {name : Name} (nd : x.bodyIds.Nodup) (at_ : ∀ v ∈ x.all, At dst v) (split : Split dst core other)
    (placement : Placement left right x.all.toFinset tab)
    (incoming : Restored x right (win.heap (values D J G name) (delivered I J p) core)) :
    x.Unanchored := by
  intro v mv
  cases eq : v.incident with
  | none => rfl
  | some n =>
    have field : Hull.Field right v.cache 7 (.ptr n) := by
      refine ⟨_,placement.cache _ (List.mem_toFinset.mpr mv),?_⟩
      rw [cached,Function.update_self,eq];rfl
    simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
    obtain ⟨r,rd,tag⟩ := incoming.at_commit field (.inr ⟨by decide,by simp⟩)
      (fun _ hit => nd.1.1.1.2.2 _ hit _ (List.mem_map_of_mem mv) rfl)
    obtain ⟨_,lk,free⟩ := at_ _ mv
    rw [split.eq] at lk
    cases Option.some.inj ((TieBookWrapper.leftRead rd).symm.trans lk)
    exact False.elim (by cases tag.symm.trans free)

end Vacant

theorem WiredBatch.free_commit
    (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩)
    (old : SpineFront.HistoricalTips job.x I K b) (left : Stationary.Assessed job false ls) (right : Stationary.Assessed job true rt)
    (chosenL : Chosen ls rt beforeHeap low_) (chosenR : Chosen ls rt beforeHeap high_)
    {joined : Join (proposal job events div jobs pair w e' win)}
    (run : CleanJoin job ls rt (proposal job events div jobs pair w e' win) joined)
    {dst : Heap} (step : Repair.Transition flip win.pre (Repair.memo ls rt) joined.t.heap dst)
    (m : Vacant.At joined.t.heap v) : Vacant.At dst v := by
  let plan := proposal job events div jobs pair w e' win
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
  exact Vacant.commit m old left right
    (fun ml mr => ⟨fun _ m => keep ml mr (alive.1 _ m),fun _ m _ n => keep ml mr (alive.2 _ m _ n)⟩)
    step

end DCH.Unified.Merger.PhysMergerFinal.Finish
