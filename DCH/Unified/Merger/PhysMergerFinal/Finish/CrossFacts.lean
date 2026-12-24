module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossAssembly
import Mathlib.Tactic

/-! Combine the order of retained keys with all freshly allocated crossing descriptors. -/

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



open DisjointCoreCreate Relabel
open ArchiveNames
namespace Assemble
variable {ctx : Context q} (c : Records q ctx) (ids : List ℕ) (g : Heap)
  (pre post : Bool → List SiteData) (rim : List Loc)
  {z : SiteData} {o : OwnerRec} {d : Bool} {k : Heap} {j : Job}


theorem site_facts (alloc : Alloc q c k ids) (old : Boundaries job.x)
    (ordinary : Ordinary (result q c ids g pre post rim))
    (legal : (painted τ J G).Legal)
    (aligned : ∀ d, ((result q c ids g pre post rim).lane d).map (Loc.eval τ) =
      (painted τ J G).side d)
    (tiles : ArchiveBound.Tilings (result q c ids g pre post rim) (painted τ J G) τ) :
    ∀ d, ∀ z ∈ (result q c ids g pre post rim).archive d,
      GraphRows.SiteFacts (result q c ids g pre post rim) d z := by
  intro d z m
  by_cases own : z.owner = none
  · have ref := ordinary _ _ m own
    exact ⟨ordinary_names ordinary legal aligned tiles m own,by simp [own],ref.keys,ref.span⟩
  exact (crossing q c ids g pre post rim alloc old m own).facts own

end Assemble
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
