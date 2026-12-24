module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookRemoval
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookStream
import Mathlib.Tactic

/-! The retained cuts remain in order and partition the old cells with the deleted cuts. -/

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
open Stationary (Assessed)
open Shorten (action revise reviseSide revised move)
open Tip (Register)
open Retiring (selected surviving Chosen Choice toRetire)
variable {d e : Bool} {ls rs bank : Tip.Register}
  {c z : Cut} {x : Data} {i : ℕ} {g : Heap}

theorem ordered_cuts (old : SpineFront.HistoricalTips job.x I K b)
    (left : Assessed job false ls) (right : Assessed job true rs)
    {h : Heap} {sel : Choice job d} (picked : Chosen ls rs h sel) (g : Heap) :
    (remaining g job ls rs d).map cutCode = (sel.left ++ sel.right).map cutCode := by
  rw [remaining_order old left right,←picked.cuts,sel.pieces]
  have nd : ((sel.left ++ sel.cs ++ sel.right).map Cut.addr).Nodup := by
    have eq := congrArg (List.map Prod.fst) (job.post.model.retained d)
    rw [List.map_map,List.map_map] at eq
    rw [←sel.pieces]
    change (job.data.cuts d).map Cut.addr = (surviving job d).map Cut.addr at eq
    rw [←eq]
    exact simple_cuts job d
  simp only [List.map_append,List.nodup_append] at nd
  let p : ℕ × ℕ × ℕ → Bool := fun t => decide (t.1 ∉ sel.cs.map Cut.addr)
  have l : (sel.left.map cutCode).filter p = sel.left.map cutCode := by
    apply List.filter_eq_self.mpr
    intro z mz
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mz
    exact decide_eq_true fun m => nd.1.2.2 _ (List.mem_map_of_mem mv) _ m rfl
  have m : (sel.cs.map cutCode).filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro z mz
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mz
    simp [p,cutCode]; exact ⟨_,mv,rfl⟩
  have r : (sel.right.map cutCode).filter p = sel.right.map cutCode := by
    apply List.filter_eq_self.mpr
    intro z mz
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mz
    exact decide_eq_true fun m => nd.2.2 _ (List.mem_append_right _ m) _ (List.mem_map_of_mem mv) rfl
  simp only [List.map_append,List.filter_append]
  change List.filter p _ ++ List.filter p _ ++ List.filter p _ = _
  rw [l,m,r,List.append_nil]

theorem cut_perm (old : SpineFront.HistoricalTips job.x I K b)
    (left : Assessed job false ls) (right : Assessed job true rs)
    {h : Heap} {sel : Choice job d} (picked : Chosen ls rs h sel) (g : Heap) :
    (((remaining g job ls rs d).flatMap Cut.ids) ++ sel.cs.flatMap Cut.ids).Perm
      ((surviving job d).flatMap Cut.ids) := by
  have code := congrArg (List.flatMap (fun t : ℕ × ℕ × ℕ => [t.1,t.2.1,t.2.2]))
    (ordered_cuts old left right picked g)
  rw [List.flatMap_map,List.flatMap_map] at code
  change (remaining g job ls rs d).flatMap Cut.ids = (sel.left ++ sel.right).flatMap Cut.ids at code
  rw [code,sel.pieces,List.flatMap_append,List.flatMap_append,List.flatMap_append,
    List.append_assoc,List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

end Outlook



namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}


namespace Assemble
variable {ctx : Context q} (c : Records q ctx) (ids : List ℕ) (g : Heap)
  (pre post : Bool → List SiteData) (rim : List Loc)

theorem losses (old : SpineFront.HistoricalTips job.x I K b) :
    let x := result q c ids g pre post rim
    ((x.cuts false ++ x.cuts true).flatMap Cut.ids ++ Body.lostCuts q).Perm
      ((surviving job false ++ surviving job true).flatMap Cut.ids) := by
  dsimp only
  have west := Outlook.cut_perm old q.selected.choice.lo q.selected.choice.hi q.selected.choice.west_ g
  have east := Outlook.cut_perm old q.selected.choice.lo q.selected.choice.hi q.selected.choice.east_ g
  rw [Body.lostCuts,List.flatMap_append,List.flatMap_append,List.flatMap_append]
  exact (Indexing.interleave _ _ _ _).trans (west.append east)

end Assemble
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
