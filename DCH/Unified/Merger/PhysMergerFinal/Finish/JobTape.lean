module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RealJobs
import Mathlib.Tactic

/-! The bridge machine installs the bypasses and keeps the exact sequence of target pairs. Their rows may be separated again after a disjoint update. -/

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

theorem Prepared.box_ids (a : Prepared plan) :
    plan.jobs.map Job.box = dividers plan.events := by
  have eq {js es} (w : Assignments plan.x plan.frame js es) :
      js.map Job.box = dividers es := by
    induction js generalizing es with
    | nil => cases es <;> first | contradiction | rfl
    | cons z js ih =>
      cases es with
      | nil => contradiction
      | cons e es => exact congrArg₂ List.cons w.1.box (ih w.2)
  exact eq a.wire.assignments

structure JobTape (plan : Plan) (rows : Heap) : Prop where
  domain : rows.keys = (dividers plan.events).toFinset
  replay : ∀ f : Heap, rows.Disjoint f → Hull.Boxes f (rows ∪ f) plan.jobs

def SafeFrame (plan : Plan) (f : Heap) :=
  ∀ i ∈ f, i ∉ dividers plan.events ∧ Away plan.x i

theorem Prepared.tape (a : Prepared plan)
    (done : Bridged plan qs rs finalHeap) :
    ∃ tape, JobTape plan tape ∧ Contains tape finalHeap := by
  obtain ⟨g,ids,drain,bound,_,tab,table,ins⟩ := done.rows
  have live (i : ℕ) (m : i ∈ dividers plan.events) : i ∈ g := by
    rw [←Finmap.mem_keys,drain.domain,Finset.mem_sdiff]
    exact ⟨Finmap.mem_keys.mpr (a.queue.present i m),fun n =>
      a.queue.separate (List.mem_toFinset.mp n) m⟩
  have keys := CrossingWire.restrictRows_keys g (dividers plan.events) live
  obtain ⟨_,_,same,done⟩ := drain.rows
  refine ⟨_,⟨keys,fun _ sep => CrossingWire.bound_boxes bound done same
    keys sep (fun _ m => by simp [restrictRows_lookup,m]) a.queue.distinct⟩,?_⟩
  intro i r rd
  have m : i ∈ dividers plan.events := List.mem_toFinset.mp
    (keys ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
  have box : i ∈ plan.jobs.map Job.box := a.box_ids.symm ▸ m
  rw [restrictRows_lookup,ite_eq_left m] at rd
  apply (ins.same _ (a.wire.free _ (List.mem_append_right _ m)) (live _ m)
    (a.wire.boxes box) ?_).trans rd
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp box
  exact (table.jobs z mz).2.1

theorem JobTape.split {rows : Heap}
    (tape : JobTape plan rows) (live : Contains rows finalHeap) (inc : Contains f finalHeap)
    (safe : SafeFrame plan f) (tracks : Tracks plan.x (installed plan.jumps plan.jobs) finalHeap)
    (prep : Prepared plan) :
    ∃ core, Tracks plan.x (installed plan.jumps plan.jobs) core ∧
      Split finalHeap core (rows ∪ f) ∧ Hull.Boxes f (rows ∪ f) plan.jobs := by
  have dis : rows.Disjoint f := fun i m n => (safe _ n).1
    (List.mem_toFinset.mp (tape.domain ▸ Finmap.mem_keys.mpr m))
  have sub : Contains (rows ∪ f) finalHeap := by
    intro i r rd
    by_cases m : i ∈ rows
    · rw [Finmap.lookup_union_left m] at rd
      exact live _ _ rd
    rw [Finmap.lookup_union_right m] at rd
    exact inc _ _ rd
  obtain ⟨core,sp,_⟩ := separate sub
  refine ⟨core,tracks.move ?_,swapSplit sp,tape.replay f dis⟩
  intro b i m
  have off : i ∉ rows ∪ f := by
    intro n
    rcases Finmap.mem_union.mp n with n|n
    · have md : i ∈ dividers plan.events :=
        List.mem_toFinset.mp (tape.domain ▸ Finmap.mem_keys.mpr n)
      exact prep.wire.free _ (List.mem_append_right _ md) b m
    exact (safe _ n).2 b m
  rw [sp.eq,Finmap.lookup_union_right off]

end DCH.Unified.Merger.PhysMergerFinal.Finish
