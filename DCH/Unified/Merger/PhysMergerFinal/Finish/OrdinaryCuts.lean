module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OrdinaryPhysical
import Mathlib.Tactic

/-! Every retained cut carries precisely the same relabeled endpoints as the lane and ordinary site records. -/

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


theorem carries : CarriesCuts job.data (result q c ids g pre post rim) (relabel q) := by
  intro d z m
  exact ⟨Outlook.refreshed g (Relabel.cut (relabel q) z),List.mem_map_of_mem m,rfl,rfl,rfl⟩

theorem ordinary_of_tiles (alloc : Alloc q c k ids) (old : Boundaries job.x)
    (names : Refine.References job.data (!b) (sta q) ∧ Refine.References job.data b ctx.rows)
    (edit : PerturbedEdit I K b p xs J G flip)
    (tiles : ∀ᶠ t in levels, ArchiveBound.Tilings (result q c ids g pre post rim) (painted t J G) t) :
    ArchiveNames.Ordinary (result q c ids g pre post rim) :=
  ordinary q c ids g pre post rim alloc old names edit (carries q c ids g pre post rim) tiles

end Assemble
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
