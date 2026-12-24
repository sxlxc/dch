module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PreSites
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutCommitFrame
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CommitProgram
import Mathlib.Tactic

/-! The shortening and detachment program hands the newly installed bypasses and the divider tape to the indexed hull traversal. -/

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

open Stationary (Assessed)
variable {ls rg : Tip.Register} {beforeHeap joined : Heap}

theorem WiredBatch.committed_core
    (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (points : HullRead job win)
    (pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩)
    (w₀ : Fresh archive ps b false sta change wire w)
    (e₀ : Fresh archive ps b true sta change wire e')
    (prep : Prepared (proposal job events div jobs pair w e' win))
    (old : SpineFront.HistoricalTips job.x I K b) (left : Assessed job false ls) (right : Assessed job true rg)
    (chosenL : Chosen ls rg beforeHeap low_) (chosenR : Chosen ls rg beforeHeap high_)
    (sites : SiteProof (proposal job events div jobs pair w e' win) f)
    (run : Joined (proposal job events div jobs pair w e' win) qs rs joined) :
    let plan := proposal job events div jobs pair w e' win
    ∃ dst core, Repair.Transition flip win.pre (Repair.memo ls rg) joined dst ∧
      Tracks plan.x (installed plan.jumps plan.jobs) core ∧
      ∃ more, Split dst core more ∧ Hull.Boxes f more plan.jobs := by
  intro plan
  obtain ⟨l,r,go,lo,hi,_⟩ := a.commit old left right pair w e' rfl rfl rfl rfl chosenL chosenR run
  obtain ⟨k,done,same,pre,keys⟩ := ninth_joined run sites
  obtain ⟨ready,core,tracks,more⟩ := a.after_tips actual edit points pair w₀ e₀ prep done lo hi
    same (pre _ _) keys
  exact ⟨_,_,⟨_,_,Repair.exec go,ready,rfl⟩,tracks,more⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
