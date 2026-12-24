module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookData
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexCombined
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

namespace Outlook
open Retiring (surviving Located)
open Shorten (revised reviseSide)
variable {g : Heap} {ls rs : Tip.Register}

theorem kept_subset (x : Data) (b d : Bool) (cs : List Cut) :
    (((cs.filterMap (reviseSide x b (scratch ls) (scratch rs) d)).map
      (refreshed g)).flatMap Cut.ids).Sublist (cs.flatMap Cut.ids) := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    rw [List.filterMap_cons,List.flatMap_cons]
    cases e : reviseSide x b (scratch ls) (scratch rs) d c with
    | none => exact ih.trans (List.sublist_append_right ..)
    | some z =>
      obtain ⟨ad,l,r⟩ := keep_addr e
      have eq : (refreshed g z).ids = c.ids := by simp [Cut.ids,refreshed,ad,l,r]
      simp only [List.map_cons,List.flatMap_cons,eq]
      exact ih.append_left _

theorem retained (d : Bool) :
    (job.data.cuts d).flatMap Cut.ids = (surviving job d).flatMap Cut.ids := by
  let F := fun e : ℕ × Loc × Loc => [e.1,e.2.1.cache,e.2.2.cache]
  have eq := congrArg (List.flatMap F) (job.post.model.retained d)
  rw [List.flatMap_map,List.flatMap_map] at eq
  exact eq

theorem cut_ids (g : Heap) (job : Work root I J K G u b flip p xs h f src out)
    (ls rs : Tip.Register) (d : Bool) :
    ((remaining g job ls rs d).flatMap Cut.ids).Sublist ((surviving job d).flatMap Cut.ids) := by
  rw [remaining,List.flatMap_map,←retained]
  exact List.Sublist.refl _

theorem location (job : Work root I J K G u b flip p xs h f src out) : ∃ tab, Located job tab := by
  obtain ⟨_,_,tab,_⟩ := job.post.indices
  have loc (v : Loc) (m : v ∈ job.data.all) : ∃ idx, TaggedLane.ViewIndex job.ext v idx (TaggedLane.MaskedAt job.x h v) := by
    obtain ⟨d,md⟩ := Ticket.locate m
    exact (job.post.live d _ md).2
  refine ⟨fun v => if h : v ∈ job.data.all then (loc v h).choose else tab v,?_⟩
  intro v mv
  exact ⟨_,(loc _ mv).choose_spec,by simp only [dite_eq_left mv]⟩

end Outlook

end DCH.Unified.Merger.PhysMergerFinal.Finish
