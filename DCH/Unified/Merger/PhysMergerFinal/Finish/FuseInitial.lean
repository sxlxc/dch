module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseEnergy
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookRenewal
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseExecute
public import DCH.Unified.Merger.PhysMergerFinal.PatchSpan
public import DCH.Unified.Merger.PhysMergerFinal.Finish.WestRelease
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


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384
namespace Fuse

variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}


theorem visible_side (job : Work root I J K G u b flip p xs h f src out) :
    (visibleInside (job.data.lane b)).length ≤ (visibleInside (job.x.lane b)).length + xs.length := by
  obtain ⟨l,r,before,after⟩ := job.post.model.span
  have len := job.patch_length
  rw [after,before,visible_append,visible_append,visible_append,visible_append]
  have bound : (visibleInside job.vs).length ≤ job.vs.length := List.length_filter_le ..
  have h : (visibleInside (job.lo :: job.a.pivot :: job.hi :: r)).length =
      (visibleInside [job.lo]).length + (visibleInside [job.a.pivot]).length +
        (visibleInside (job.hi :: r)).length := by
    exact (visible_append ([job.lo] ++ [job.a.pivot]) _).trans
      (congrArg (· + _) (visible_append _ _))
  omega

theorem energy_edit (job : Work root I J K G u b flip p xs h f src out) :
    energy job.data ≤ energy job.x + xs.length := by
  have bound (d : Bool) : (job.data.cuts d).length ≤ (job.x.cuts d).length := by
    have n := (congrArg List.length (job.post.model.retained d)).le
    rw [List.length_map,List.length_map] at n
    refine n.trans ?_
    unfold CutList.retainedCuts
    split
    · exact List.length_filter_le ..
    exact le_rfl
  have cuts := Nat.add_le_add (bound false) (bound true)
  have first := visible_side job
  have other := job.post.model.other
  change (visibleInside job.data.all).length + _ + _ ≤ (visibleInside job.x.all).length + _ + _ + _
  rw [Data.all,Data.all,visible_append,visible_append]
  cases b <;> simp only [Bool.not_true,Bool.not_false] at other <;> rw [other] <;> omega

theorem energy_initial (job : Work root I J K G u b flip p xs h f src out)
    {x : Data} (tags : Relabel.Links)
    (same : ∀ v, (Relabel.loc tags v).shortcut = v.shortcut)
    (lane : ∀ d, x.lane d = (job.data.lane d).map (Relabel.loc tags))
    (count : ∀ d, (x.cuts d).length = (job.data.cuts d).length) :
    energy x ≤ energy job.x + xs.length := by
  have eq : x.all = job.data.all.map (Relabel.loc tags) := by
    rw [Data.all,Data.all,List.map_append,lane,lane]
  apply Eq.trans_le _ (energy_edit job)
  rw [energy,energy,count,count,eq,List.filter_map,List.length_map]
  simp only [Function.comp_def,same]

open Block
theorem energy_result {r₀ : Block.Frame (3+N)}
    (q : Block.Routed r₀ y events div initial final s a elapsed work)
    {ctx : Context q} (c : Records q ctx) (ids : List ℕ) (g : Heap)
    (pre post : Bool → List SiteData) (rim : List Loc) :
    energy (Assemble.result q c ids g pre post rim) ≤ energy job.x + xs.length := by
  exact energy_initial job (Assemble.relabel q) (Excursion.keep q.selected.choice.lo q.selected.choice.hi)
    (fun _ => rfl) (by
      intro d
      change ((job.data.cuts d).map _).length = _
      rw [List.length_map])

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
