module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.HullWindow
import Mathlib.Tactic

/-! A concrete back plan for the two prepared slabs and freshly linked archives. All wiring and queue inputs are facts about the actual store. -/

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

/-- Restrict the mathematical links to actual search rows. Out-of-range
values are invisible to the pointer machine and have no owner. -/
def scopedLinks (x : Data) : Bypasses :=
  fun b i dir => if i < (path x b).length then x.jump b i dir else none

theorem scope (tracks : Tracks x x.jump h) : Tracks x (scopedLinks x) h := by
  refine ⟨fun b => ?_,tracks.apart⟩
  have t := tracks.lane b
  refine ⟨⟨t.injective,t.prev_eq,t.next_eq,?_⟩,?_⟩
  · intro i hi d j e
    exact t.directed i hi d j (by simpa only [scopedLinks,ite_eq_left hi] using e)
  intro i hi
  change i < (path x b).length at hi
  rw [t.nodeRow _ hi]
  simp only [TaggedBridgeSearch.taggedRow,PointerBridgeSearch.ptrRow,scopedLinks,ite_eq_left hi]

def proposal (job : Work root I J K G u b flip p xs h f src out)
    (events : List Event) (div : Heap) (jobs : List Job)
    {low : Choice job false} {high : Choice job true} {wi : low.Input} {ei : high.Input}
    {m : TieBookWrapper.Mem} (pair : Pair wi ei m) (w : FreshSites l) (e : FreshSites r')
    (win : Hull.Window) : Plan :=
  let frame := siteLinkHeap w e pair.r.output.heap
  ⟨queueStart frame events,frame,queuePhy frame div job.ext,job.data,scopedLinks job.data,
    reheader frame jobs,emitted events,pair.l.plan,pair.r.plan,l,r',win⟩

structure Prepared (plan : Plan) where
  queue : QueueInput plan.start plan.events plan.frame plan.phy
  tracks : Tracks plan.x plan.jumps plan.frame
  wire : Wiring plan.x plan.frame plan.events plan.jobs

theorem WiredBatch.propose (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (pair : Pair west east ⟨lane,wire.heap⟩)
    (w₀ : Fresh archive ps b false sta change wire w)
    (e₀ : Fresh archive ps b true sta change wire e')
    (search : Bridge.Searches job events div) (win : Hull.Window) :
    let plan := proposal job events div jobs pair w e' win
    Nonempty (Prepared plan) ∧ plan.jobs.map Job.box = CrossingWire.boxIds ps ∧
      ∀ᶠ τ in levels, ∀ z ∈ plan.jobs, Ticket.Owner τ (painted τ J G) z := by
  intro plan
  obtain ⟨⟨queue⟩,tracks,wiring⟩ := a.open_jobs actual edit pair w₀ e₀ search
  refine ⟨⟨queue,scope tracks,wiring⟩,(reheader_boxes _ _).trans a.order.boxes,?_⟩
  filter_upwards [a.owners] with τ each
  intro z mz
  obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mz
  exact each j mj

theorem Prepared.install (a : Prepared plan) :
    ∃ t qs rs, repairBridges.Runs (repairArgs plan.start plan.jobs) t
      (queueWork plan.events.length rs+69*plan.events.length+2)
      (plan.start.size+2*plan.events.length) ∧ Bridged plan qs rs t.heap := by
  obtain ⟨t,g,qs,rs,ids,run,done,bound,tracks,ins⟩ :=
    repairBridges_runs a.queue a.tracks a.wire
  exact ⟨_,_,_,run,_,_,done.reroute,bound,tracks,ins⟩

theorem Prepared.stages (a : Prepared plan)
    (cuts : ∀ qs rs h, Bridged plan qs rs h → ∃ f, CutInput plan.left plan.right h f)
    (sites : ∀ qs rs g, WithCuts plan qs rs g → ∃ l r, Segment.Ready l g ∧
      Segment.Ready r (l.result 4 g) ∧ siteArgs l r = siteArgs plan.west plan.east ∧
      l.fresh.length + r.fresh.length = plan.count) : Nonempty (Stages plan) :=
  ⟨a.queue,a.tracks,a.wire,cuts,sites⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
