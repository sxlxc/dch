module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RecordPlan
import Mathlib.Tactic

/-! Actual reconstruction and commit for two discharged cut choices, with the new owner and index addresses retained. -/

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

variable {ctx : Context q}

abbrev Predict (c : Records q ctx) (ids : List ℕ) (x : Data) (tags : Links) :=
  Indexing.Forecast job (q.selected.ls 5) (q.selected.rs 5) c.plan ctx.items
    (sta q) ctx.rows ids x tags ctx.bg

abbrev Alloc (c : Records q ctx) (k : Heap) (ids : List ℕ) :=
  Indexing.Allocated job c.plan k ctx.archive ctx.boxes ids ctx.bg

def Predictable (c : Records q ctx) :=
  ∀ k ids, Alloc q c k ids → ∃ x tags, Predict q c ids x tags

end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
