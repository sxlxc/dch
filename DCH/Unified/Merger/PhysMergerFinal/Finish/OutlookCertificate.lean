module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookUnique
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ContextGeometry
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

namespace Block
open DisjointCoreCreate Relabel
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)

namespace Assemble
variable {ctx : Context q} (c : Records q ctx) (ids : List ℕ) (g : Heap)
  (pre post : Bool → List SiteData) (rim : List Loc)

open DisjointCoreCreate.Bridge
variable {x : Data} {tags : Links}

theorem certify {bg : Basis job} (edit : PerturbedEdit I K b p xs J G flip)
    (geo : Body.Geometry job x tags bg)
    (map : ∀ d, x.lane d = (job.data.lane d).map (loc tags))
    (free : x.Unanchored) (sub : x.hull ⊆ x.all) :
    ∀ᶠ t in levels, BareCertificate t (painted t J G) x := by
  have legal := edit.pivot.2.2.2
  have side {v : Loc} {d} (m : v ∈ x.lane d) : v.side = d := by
    rw [map] at m
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    exact Indexing.loc_side job (v:=u) mu
  filter_upwards [geo.visible,geo.renewal.facts,geo.renewal.strict,geo.tilings,geo.marks.owners,geo.marks.bracket_at,
    TieBookWrapper.padded legal G,CertRefine.PerturbBridge.tests J.points,
    Seek.nested legal G,job.post.model.exact] with t rim_ facts strict tiles owners brackets pad test nested model
  have lanes (d) : (x.lane d).map (Loc.eval t) = (painted t J G).side d := by
    rw [map,List.map_map]
    exact (model d).2.1
  have pool : ∀ v ∈ x.all, v.point ∈ activePool J.points := by
    intro v m
    obtain ⟨d,md⟩ : ∃ d, v ∈ x.lane d :=
      (List.mem_append.mp m).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
    apply CutList.active_source (I:=J) (b:=d) (K:=G) (Finset.Subset.refl _)
    rw [← job.post.model.src]
    rw [map] at md
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp md
    exact List.mem_map.mpr ⟨u,mu,rfl⟩
  have shape : DisjointCoreBack.Shape x J (painted t J G) t :=
    ⟨nested,pool,lanes,[],x.hull,[],by simp,by simp [rim_]⟩
  have pr := shape.project_of_lanes (fun m => side m) sub pad test
  refine ⟨?_,rim_,?_,Or.inr free,fun _ n _ m => ((geo.partners _ n _ m).correct pr).1⟩
  · intro d
    have f := facts d
    refine ⟨lanes d,f.valid,f.active,f.apart,owners d,geo.marks.pool d,
      strict d,brackets d,geo.polarity d,?_,tiles d⟩
    intro z m _ e
    have hit := ((geo.partners _ (Log.both m) _ e).correct pr).2
    rw [geo.polarity d z m] at hit
    exact hit
  rw [←pr.edges]
  have perm := geo.edges.map (evalEdge t)
  rw [Archive.ownerPairs,List.map_map] at perm
  exact perm

end Assemble
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
