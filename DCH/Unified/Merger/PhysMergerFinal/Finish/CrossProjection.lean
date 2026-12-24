module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossFacts
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RealJobs
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookCertificate
import Mathlib.Tactic

/-! The candidate hull projects to the symbolic bridge geometry before incident indexing. -/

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


open DisjointCoreCreate.Bridge (Projection)

theorem projected (edit : PerturbedEdit I K b p xs J G flip)
    (sub : rim ⊆ (result q c ids g pre post rim).all)
    (visible : ∀ᶠ τ in levels, rim.map (Loc.eval τ) = (painted τ J G).visible) :
    ∀ᶠ τ in levels, Projection (result q c ids g pre post rim) J (painted τ J G) τ := by
  let x := result q c ids g pre post rim
  let tags := relabel q
  have map (d) : x.lane d = (job.data.lane d).map (loc tags) := rfl
  have legal := edit.pivot.2.2.2
  have side {v : Loc} {d} (m : v ∈ x.lane d) : v.side = d := by
    rw [map] at m
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    exact Indexing.loc_side job (v:=u) mu
  filter_upwards [visible,TieBookWrapper.padded legal G,CertRefine.PerturbBridge.tests J.points,
    Seek.nested legal G,job.post.model.exact] with t rim_ pad test nested model
  have lanes (d) : (x.lane d).map (Loc.eval t) = (painted t J G).side d := by
    rw [map,List.map_map]
    exact (model d).2.1
  have pool : ∀ v ∈ x.all, v.point ∈ activePool J.points := by
    intro v m
    obtain ⟨d,md⟩ : ∃ d, v ∈ x.lane d :=
      (List.mem_append.mp m).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
    apply CutList.active_source (I:=J) (b:=d) (K:=G) (Finset.Subset.refl _)
    rw [←job.post.model.src]
    rw [map] at md
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp md
    exact List.mem_map.mpr ⟨u,mu,rfl⟩
  have order : x.hull.map (Loc.eval t) = (painted t J G).visible := rim_
  have shape : DisjointCoreBack.Shape x J (painted t J G) t :=
    ⟨nested,pool,lanes,[],x.hull,[],by simp,by simp [order]⟩
  exact shape.project_of_lanes (fun m => side m) sub pad test

theorem realized (edit : PerturbedEdit I K b p xs J G flip)
    (search : Start.Bridge.Searches job events div) :
    ∀ᶠ τ in levels, ∀ i ∈ c.plan.jobs, Ticket.Realized τ (painted τ J G) i := by
  apply ctx.batch.realized (enc:=a) (target:=middle r) (elapsed:=elapsed)
    (s:=s) edit search _ c.plan.frame
  filter_upwards [q.selected.passages] with τ p
  obtain ⟨first,p,_⟩ := p
  exact ⟨first,p.taken.shelf⟩

end Assemble
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
