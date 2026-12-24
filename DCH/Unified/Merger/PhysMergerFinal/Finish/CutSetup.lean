module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutIncident
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexLayout
import Mathlib.Tactic

/-! Segment readiness and frame protection after erasing retired cut hits. -/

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

variable {beforeHeap : Heap} {ls rt : Tip.Register} {c : Cut} {z : Choice job d}
  {pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩}


structure Washed (job : Work root I J K G u b flip p xs h f src out)
    (plan : Plan) (book : Indexing.Old.Journal) (k : Heap) (w : CutUndo.Scratch) : Prop where
  run : Margin.purge.Runs ⟨Margin.payload book,k⟩ w Margin.price k.keys.card
  edit : CutUndo.Edits k w.heap (Margin.touched book)
  frame : ∀ i, Watch plan f i → w.heap.lookup i = k.lookup i
  lane : ∀ i ∈ job.data.all.map Loc.addr, w.heap.lookup i = k.lookup i

structure CutSetup (job : Work root I J K G u b flip p xs h f src out)
    (left right : Word) (plan : Plan) (book : Indexing.Old.Journal) : Prop where
  rows : ∀ qs rs g k, WithCuts plan qs rs g → CutUndo.Cleaned job left right g k →
    ∃ w, Washed job plan book k w ∧ ∃ l t, Segment.Ready l w.heap ∧ Segment.Ready t (l.result 4 w.heap) ∧
      siteArgs l t = siteArgs plan.west plan.east ∧
      l.fresh.length + t.fresh.length = plan.count ∧
      ∀ i, Watch plan f i → l.Outside i ∧ t.Outside i

namespace Indexing
variable {left right : Word}

theorem after_cleaned {book : Indexing.Old.Journal} (ready : ∀ qs rs g k, WithCuts plan qs rs g →
    CutUndo.Cleaned job left right g k →
    ∃ w, Washed job plan book k w ∧
    ∃ (x : Data) (tab : IncidentTable) (lo hi : List SiteData) (keep : Bool → List SiteData),
      Refers plan.west lo ∧ Refers plan.east hi ∧ Bounded x ∧
      Survey (layout x tab) (Watch plan f) x w.heap (select plan.west lo) (select plan.east hi) ∧
      Source (layout x tab) x w.heap (select plan.west lo) (select plan.east hi) keep) :
    CutSetup job left right plan book := by
  constructor
  intro qs rs g k done clean
  obtain ⟨z,wash,x,tab,lo,hi,keep,w,e,b,survey,src⟩ := ready qs rs g k done clean
  obtain ⟨us,vs,out⟩ := (survey.input src b (layout_full x tab)).run
  refine ⟨z,wash,_,_,out.west.ready,out.east.ready,?_,?_,fun i m =>
    ⟨out.west.outside i m,out.east.outside i m⟩⟩
  · change siteArgs (select plan.west lo) (select plan.east hi) = _
    rw [siteArgs,w.input,e.input];rfl
  exact congrArg₂ (· + ·) w.slots e.slots

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
