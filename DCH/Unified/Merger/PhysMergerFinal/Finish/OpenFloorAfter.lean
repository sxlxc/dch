module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenLoadRims
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenFloor
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginBasisOf
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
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


namespace Block.Opened
open EnclosedSpan.SweepEdges.SideRun
open EnclosedSpan.SweepEdges.SideRun.Board (Compact DeviceWidth)
open WingChain
open BackPrep (Source storeReg)
open ArchivePath (archives)
open FingerTree24Mut (Step)


open EnclosedSpan.SweepEdges

theorem floor (sc : Margin.Scope job)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (sp : Split sc.recorded.heap sc.ext archive) :
    Contains (floorHeap job) sc.recorded.heap := by
  have nd : (root :: (floorKeys job ++ job.data.both.flatMap SiteData.ids)).Nodup :=
    Indexing.retained_simple actual edit (Margin.Scope.table job).choose_spec
  obtain ⟨head,rest⟩ := List.nodup_cons.mp nd
  intro i row lk
  have used : i ∈ floorKeys job := by
    by_contra bad
    rw [floorHeap,CrossingWire.restrictRows_lookup,ite_eq_right bad] at lk
    contradiction
  have distinct : i ≠ root := by
    intro e
    rw [e] at used
    exact head (List.mem_append_left _ used)
  have clear : i ∉ job.data.both.flatMap SiteData.ids :=
    fun m => (List.nodup_append.mp rest).2.2 _ used _ m rfl
  rw [sp.eq]
  exact TieBookWrapper.leftRead ((sc.read distinct clear).trans (floor_inc job _ _ lk))

end Block.Opened

end DCH.Unified.Merger.PhysMergerFinal.Finish
