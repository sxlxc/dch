module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinOptions
import Mathlib.Tactic

/-! The static lane and archive conditions imply both pin obligations across all sufficiently small perturbations. -/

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
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open SpineCore.Init TwoPhaseEngine Overlay Historical PhysMergerStep Set
namespace PinCourse
variable {d : Bool} {z : SiteData} {τ : Params}

open DisjointCoreCreate
open Excursion (tags)
variable {x : Data} {base : Heap} {ls rs : Tip.Register} {i : ℕ}
  {l r : List Loc} {A B : Inputs} {c k : Columns} {pre post : List SiteData}
  {w : SpineBack.Window}
local notation "relabel" => Relabel.loc (Excursion.tags ls rs)
local notation "reuse" => Incident.site (Excursion.tags ls rs)

def Covered (job : Work root I J K G u b flip p xs h f src out)
    (x : Data) (w : SpineBack.Window) :=
  ∀ᶠ t in levels, ∀ cols, Geometry t (painted t I K) job.x h cols →
    Block.Body.SafeColumns job x w t cols ∧ Options job x w t cols

theorem covered {name : Name} (edit : PerturbedEdit I K b p xs J G flip)
    (keep : ∀ v, (relabel v).shortcut = v.shortcut)
    (graph : Graph x i base) (logic : BareLogical x J G name)
    (ret : Retained job x w ls rs pre post)
    (interval : Interval x w) (active : Exact x w J G)
    (preserved : ∀ᶠ t in levels, ∀ z ∈ pre ++ post,
      (Axis.columns t (painted t J G) x).lo (reuse z) = (Axis.columns t (painted t I K) job.x).lo z ∧
      (Axis.columns t (painted t J G) x).hi (reuse z) = (Axis.columns t (painted t I K) job.x).hi z) :
    Covered job x w := by
  obtain ⟨l,r,past,now⟩ := job.post.model.span
  have st : Stable job relabel l r :=
    ⟨past,now,fun _ _ => keep _,fun _ _ => keep _,.inr (keep _)⟩
  filter_upwards [active,preserved,margins job edit ret.cut,models (before job).logical,models_before logic]
    with t valid eq away m n cols past
  have step : Passage job x w ls rs pre post l r t cols :=
    ⟨ret,st,interval,recast m past,n,away cols past,fun z mz =>
      ⟨(eq z mz).1.trans (column m past (ret.was mz)).1,
        (eq z mz).2.trans (column m past (ret.was mz)).2⟩,valid⟩
  exact ⟨step.safe graph,step.options graph keep⟩

end PinCourse
end DCH.Unified.Merger.PhysMergerFinal.Finish
