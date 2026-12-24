module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookRenewal
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexLanes
public import DCH.Unified.Merger.PhysMergerFinal.Finish.StationaryCommit
import Mathlib.Tactic

/-! The restored labels point into the surviving cut list, with each above-chord test realized by its label. -/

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

namespace Outlook
open DisjointCoreCreate Relabel
open Excursion (release)
open Stationary (Assessed Tried)
open Shorten (Place action reviseSide revise revised move)
variable {d e : Bool} {ls rs bank : Tip.Register} {c z : Cut} {x : Data} {i : ℕ}
  {v w : Loc} {k g g' : Heap} {lo hi t : Tip.Scratch}
local notation "F" => loc (Excursion.tags ls rs)

variable {hist : Bool → List SiteData} {rim : List Loc} {pres : Option (Bool → List SiteData)}
local notation "M" => view job ls rs g hist rim pres

def OwnersAt (x : Data) (d : Bool) (τ : Params) :=
  ∀ v ∈ x.lane d, ∀ c ∈ x.cuts d, v.shortcut = some c.addr ↔
    ∃ k, c.symbolic.evalOption τ = some k ∧ k.height (v.eval τ).1 < (v.eval τ).2

def TargetsAt (x : Data) (d : Bool) :=
  ∀ v ∈ x.lane d, ∀ i ∈ v.shortcut, i ∈ (x.cuts d).map Cut.addr

theorem marked (_edit : PerturbedEdit I K b p xs J G flip)
    (_old : SpineFront.HistoricalTips job.x I K b) (west : Assessed job false ls) (east : Assessed job true rs) :
    ∀ᶠ τ in levels, ∀ d, OwnersAt M d τ ∧ TargetsAt M d := by
  filter_upwards [job.post.model.exact] with τ model d
  constructor
  · intro v mv c mc
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mc
    rw [Excursion.keep west east]
    exact (model d).2.2 u mu q mq
  intro v mv i mi
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mv
  rw [Excursion.keep west east] at mi
  obtain ⟨c,mc,addr⟩ := job.post.targets d _ mu i mi
  exact List.mem_map.mpr ⟨refreshed g (Relabel.cut (Excursion.tags ls rs) c),List.mem_map_of_mem mc,addr⟩

theorem endpoints (edit : PerturbedEdit I K b p xs J G flip)
    (old : ∀ d, SpineFront.HistoricalTips job.x I K d)
    (_west : Assessed job false ls) (_east : Assessed job true rs) :
    ∀ d, SpineFront.HistoricalTips M J G d := by
  obtain ⟨_,_,post⟩ := job.post.slab
  intro d
  filter_upwards [job.post.model.historical post edit (old d)] with τ history z mz w mw gone
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp mz
  apply history v m w mw
  intro here
  apply gone
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp here
  exact List.mem_map.mpr ⟨F u,List.mem_map_of_mem mu,rfl⟩

theorem tags (old : TaggedCuts job.x) : TaggedCuts M := by
  intro d z mz
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp mz
  exact TaggedCuts.after_front job old d v m

theorem retained_bracket {vs : List Loc} (west : Assessed job false ls)
    (east : Assessed job true rs) (br : Bracket vs c v w) :
    Bracket (vs.map F) (refreshed g (Relabel.cut (Excursion.tags ls rs) c)) (F v) (F w) := by
  refine ⟨List.mem_map_of_mem br.left,List.mem_map_of_mem br.right,?_,?_,?_,?_,?_,?_⟩
  · rw [Excursion.keep west east];exact br.neLeft
  · rw [Excursion.keep west east];exact br.neRight
  · rw [List.map_map];exact br.leftTip
  · rw [List.map_map];exact br.rightTip
  · obtain ⟨a,m,h⟩ := br.nonempty
    exact ⟨F a,List.mem_map_of_mem m,(Excursion.keep west east a).trans h⟩
  filter_upwards [br.run] with τ run
  rw [List.pairwise_map]
  refine ⟨run.1,?_⟩
  intro u mu
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp mu
  rw [Excursion.keep west east]
  exact run.2 _ m

end Outlook
end DCH.Unified.Merger.PhysMergerFinal.Finish
