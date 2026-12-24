module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenOutside
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinMargin
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OrdinaryWings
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

open SpineFront ArchivePath TaggedLane Extract Crossing
open DisjointCoreCreate hiding addresses ids
namespace Outlook
open EnclosedSpan
variable {us vs left right : List SiteData} {l r : Bool} {stock : Bool → List SiteData}




theorem Expanded.exterior (cut : Expanded job stock us left right vs l r)
    (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ τ in levels, ∀ cols, Geometry τ (painted τ I K) job.x h cols →
      PinCourse.Exterior job τ cols us vs := by
  filter_upwards [PinCourse.margins job edit cut.cut] with τ m c g z mz pol t hit
  have sub : z ∈ (us ++ left) ++ (right ++ vs) := by
    simpa only [List.mem_append] using
      Or.imp (fun a => Or.inl (b:=z ∈ left) a) (fun a => Or.inr (a:=z ∈ right) a) (List.mem_append.mp mz)
  rcases m c g z sub pol t hit with ⟨a,lt⟩|⟨a,lt⟩
  · refine .inl ⟨?_,lt⟩
    exact (List.mem_append.mp a).resolve_right (fun n => (Bool.not_eq_self _).mp (pol.symm.trans (cut.west z n)))
  refine .inr ⟨?_,lt⟩
  exact (List.mem_append.mp a).resolve_left (fun n => (Bool.not_eq_self _).mp (pol.symm.trans (cut.east z n)))

end Outlook
end DCH.Unified.Merger.PhysMergerFinal.Finish
