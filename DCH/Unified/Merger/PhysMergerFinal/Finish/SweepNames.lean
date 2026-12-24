module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalIndex
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Record
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Index.Program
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

open Refine Overlay CertRefine
namespace SweepNames

theorem history {S T : Finset Point} {H : Finset Shortcut} {x : Data} {d : Bool}
    {W : EdgeWindows S (discretize T H)} {base last : Heap} {prior fresh : List Event}
    {items : List (Mixed.Sweep.Item S T H)} {ys : List SiteData} {a₀ c₀ k₀ : ℕ}
    (hist : Forward.History x d h τ W base s prior items last y ys fresh a₀ c₀ k₀) :
    Refine.Carries x (!d) (items.flatMap Refresh.workJobs) ys := by
  induction hist with
  | stop => simp [Refine.Carries,References]
  | step one _ _ ih =>
    intro names z m
    rw [List.flatMap_cons] at names
    rcases List.mem_append.mp m with m|m
    · exact ih (fun _ n => names _ (List.mem_append_right _ n)) z m
    cases one with
    | reverse => contradiction
    | scan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ carry =>
      exact carry (fun _ n => names _ (List.mem_append_left _ n)) z m

theorem transfer {x : Data} {d : Bool} {ys zs : List SiteData}
    (changes : List.Forall₂ Normal.Change ys zs)
    (start : References x d ys) : References x d zs := by
  induction changes with
  | nil => exact start
  | cons a _ ih =>
    obtain ⟨_,_,_,rfl,_⟩ := a
    have one := start _ List.mem_cons_self
    refine List.forall_mem_cons.mpr ⟨⟨one.polarity,one.span,one.lo,one.hi,one.keys⟩,?_⟩
    exact ih fun _ n => start _ (.tail _ n)

theorem names (d : Passage first s y events div initial final work)
    (start : ReadyNames job.data (!b) (first.pass.plans.flatMap Refresh.Parcel.jobs)) :
    References job.data (!b) d.result.sta ∧ References job.data b d.result.edit := by
  have all := history first.pass.history
  rw [Refresh.Parcel.workJobs] at all
  refine ⟨transfer d.result.normal.sta_change ?_,
    transfer d.result.normal.edit_change d.result.price.references⟩
  intro z m
  rw [d.result.stationary] at m
  exact all start _ (first.ordered.parked.subset (List.mem_reverse.mp m))

end SweepNames

end DCH.Unified.Merger.PhysMergerFinal.Finish
