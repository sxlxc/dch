module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexSurvey
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FreeCommit
import Mathlib.Tactic

/-! Transport the inactive cache field through the whole two-lane write.
The forecast specifies only address projection and endpoint hits. -/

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

namespace Indexing
variable {left right : Word}

variable  {row : Row} {z y' : SiteData} {j : Job} {it : Item}
  {ss : List SiteData} {word : Word}


end Indexing

namespace WiredBatch
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
  {ids : List ℕ} {tags : DisjointCoreCreate.Relabel.Links}
  {westSite : FreshSites (bg.segment ps sta change false)}
  {eastSite : FreshSites (bg.segment ps sta change true)}
  (w₀ : Fresh archive ps b false sta change wire westSite)
  (e₀ : Fresh archive ps b true sta change wire eastSite)
  (prep : Prepared (proposal job events div jobs pair westSite eastSite win))
  (left : Chosen ls rt beforeHeap low_) (right : Chosen ls rt beforeHeap high_)
  (image : PlainImage archive sta change)
include batch actual edit w₀ e₀ prep left right image

theorem publish_free
    (free : job.x.Unanchored)
    (old : ∀ d, Targets job.x d (job.x.archive (!d)))
    (chord : SpineFront.HistoricalTips job.x I K b) (lo : Stationary.Assessed job false ls) (hi : Stationary.Assessed job true rt)
    {joined : Join (proposal job events div jobs pair westSite eastSite win)}
    (run : CleanJoin job ls rt (proposal job events div jobs pair westSite eastSite win) joined)
    (cover : Certified job (ls 5) (rt 5) bg joined.book)
    (alloc : Allocated job (proposal job events div jobs pair westSite eastSite win)
      run.base archive boxes ids bg)
    (fc : Indexing.Forecast job (ls 5) (rt 5) (proposal job events div jobs pair westSite eastSite win)
      ps sta change ids x tags bg)
    {dst : Heap} (step : Repair.Transition flip win.pre (Repair.memo ls rt) joined.t.heap dst)
    {base placed core other : Heap} {D : Directory} {name : Name}
    (split : Split dst core other) (placement : Placement base placed x.all.toFinset tab)
    (incoming : Restored x placed
      (win.heap (values D J G name) (delivered I J p) core)) :
    x.Unanchored := by
  obtain ⟨tab',loc,col⟩ := batch.columns actual edit w₀ e₀ run.rebuilt run.scrubbed
  let plan := proposal job events div jobs pair westSite eastSite win
  let fresh := prefixRows plan ids ps sta change b tags
  let newTab := Indexing.mapped job (DisjointCoreCreate.Relabel.loc tags) tab'
  have obs := batch.survey actual edit w₀ e₀ prep left right image
    run.rebuilt run.scrubbed alloc fc loc col
  have known := cover fc.projection fc.body fc.reverse loc
  have same := known.steady obs.pins run.wash.edit
  have prior : Source (layout x newTab) x run.stage.heap
      (select plan.west (fresh false)) (select plan.east (fresh true))
      (fun d => Indexing.refresh tags (bg.stock d)) := by
    apply batch.source actual edit w₀ e₀ run.rebuilt left right run.scrubbed fc.projection
      old fc.body fc.targets (fun d => refresh_targets tags (bg.stock d)) _ loc col known obs.pins run.wash.edit
    intro d
    cases d <;> exact fc.archive _
  have preserved := batch.free_join actual edit w₀ e₀ run free fc.projection loc same
    (prefix_refers job plan ids ps sta change tags false bg)
    (prefix_refers job plan ids ps sta change tags true bg)
    ((obs.transport same).input prior fc.bound (layout_full x newTab))
  apply Vacant.publish fc.body _ split placement incoming
  intro v mv
  exact batch.free_commit pair chord lo hi left right run step (preserved _ mv)

end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
