module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookStream
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexedCurrent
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


theorem source_eq (d : Bool) :
    ((result q c ids g pre post rim).lane d).map Loc.point = source J G d := by
  change ((job.data.lane d).map (loc (relabel q))).map Loc.point = _
  rw [List.map_map]
  exact job.post.model.src d

theorem hull (edit : PerturbedEdit I K b p xs J G flip) (D : Directory) :
    ∃ rim u', IndexedHull.Names (result q c ids g pre post rim) J G u' ∧
      IndexedHull.Updated job.x (result q c ids g pre post rim) c.win D I J K G p u u' ∧
      ∀ᶠ t in levels, rim.map (Loc.eval t) = (painted t J G).visible := by
  have moved : IndexedHull.Carried job.data (result q c ids g pre post []) := by
    intro d v m
    exact ⟨loc (relabel q) v,List.mem_map_of_mem m,rfl,rfl,rfl⟩
  obtain ⟨u',rim,names,_,fresh⟩ := c.read.current edit D moved (source_eq q c ids g pre post [])
  refine ⟨rim,u',names,fresh,?_⟩
  filter_upwards [rimSplice edit fresh.2.2.2.2] with t rt
  obtain ⟨l,m,r,eq,view⟩ := rt
  change rim = _ at eq
  rw [eq,List.map_append,List.map_append,view]

end Assemble
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
