module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookHull
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutRevisedFacts
public import DCH.Unified.Merger.PhysMergerFinal.Finish.StationaryCommit
public import DCH.Unified.Merger.PhysMergerFinal.Finish.KeptGeometry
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



theorem family (τ : Params) (d : Bool) :
    (result q c ids g pre post rim).family τ d = job.data.family τ d := by
  unfold Data.family
  change (((job.data.cuts d).map _).filterMap _).toFinset = _
  rw [List.filterMap_map]
  rfl

theorem facts (_old : SpineFront.HistoricalTips job.x I K b) (_edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ τ in levels, ∀ d, CutFacts (result q c ids g pre post rim) (painted τ J G) τ d := by
  filter_upwards [job.post.model.exact] with τ model d
  obtain ⟨geo,src,_⟩ := model d
  constructor
  · rw [←src,List.length_map]
    change ((job.data.cuts d).map _).length ≤ _
    rw [List.length_map]
    exact Shorten.bounded job d
  · intro z mz
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp mz
    exact geo.valid v m
  · rw [family]
    exact geo.active
  rw [family]
  exact geo.apart

def Density (x : Data) (J : Inputs) (G : Finset Point) :=
  ∀ᶠ τ in levels, ∀ d, ArchiveSpacing τ ((painted τ J G).side d).toFinset
    ((painted τ J G).side (!d)).toFinset (x.family τ (!d))
    ((x.archive d).filter fun z => z.owner.isNone)

theorem geometry (old : ∀ d, SpineFront.HistoricalTips job.x I K d) (edit : PerturbedEdit I K b p xs J G flip)
    (tags : TaggedCuts job.x) :
    SurvivingGeometry (result q c ids g pre post rim) J G := by
  obtain ⟨_,_,post_⟩ := job.post.slab
  constructor
  · intro d z mz
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp mz
    exact TaggedCuts.after_front job tags d v m
  · intro d
    filter_upwards [job.post.model.historical post_ edit (old d)] with τ history z mz w mw gone
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp mz
    apply history v m w mw
    intro here
    apply gone
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp here
    exact List.mem_map.mpr ⟨DisjointCoreCreate.Relabel.loc (relabel q) u,List.mem_map_of_mem mu,rfl⟩
  · exact facts q c ids g pre post rim (old b) edit
  filter_upwards [job.post.model.exact,post_.logical.cert,TieBookWrapper.padded edit.pivot.2.2.1 K]
    with τ model prior pad d k mk
  rw [family] at mk
  have active := ((model d).1.exactFamily k).mp mk
  exact ((prior.directions d).strictLocal k active.1).shrink (model (!d)).1.shrink
    (model d).1.shrink (fun _ hp => mem_upperChain.mp
      (pad.legal.side_canonical d ▸ List.mem_toFinset.mp hp))

end Assemble
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
