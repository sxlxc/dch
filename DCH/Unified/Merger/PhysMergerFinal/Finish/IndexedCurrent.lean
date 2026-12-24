module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexedNames
public import DCH.Unified.Merger.PhysMergerFinal.Finish.HullWindow
import Mathlib.Tactic

/-! The current hull names and their perturbation-independent geometric splice are determined by the final lane records. -/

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

open IndexedHull
variable {win : Hull.Window} {d : Directory} {y : Data}

theorem HullRead.current (where_ : HullRead job win)
    (edit : PerturbedEdit I K b p xs J G flip) (d : Directory)
    (move : Carried job.data y) (src : ∀ c, (y.lane c).map Loc.point = source J G c) :
    ∃ u' out, Names y J G u' ∧ (∀ q ∈ I.visible, q ≠ p → u' q = u q) ∧
      Updated job.x {y with hull := out} win d I J K G p u u' := by
  obtain ⟨_,_,before⟩ := job.post.slab
  obtain ⟨_,_,_,live,_⟩ := before.input
  have stable : Stable job.x y (u p) := by
    intro c v mv ne
    have off : v ≠ job.a.pivot := by rintro rfl;exact ne before.pivot
    exact move c v (job.post.model.persist mv off)
  obtain ⟨u',names,keep⟩ := choose_names before.logical live.graph edit stable src
  obtain ⟨out,splice⟩ := rebuild before.logical live.graph edit where_.old stable.survives keep names d
  exact ⟨u',out,names,keep,splice⟩

theorem HullRead.forecast (where_ : HullRead job win)
    (edit : PerturbedEdit I K b p xs J G flip) (d : Directory) :
    ∃ u' out, Names job.data J G u' ∧ (∀ q ∈ I.visible, q ≠ p → u' q = u q) ∧
      Updated job.x {job.data with hull := out} win d I J K G p u u' :=
  where_.current edit d (fun _ v n => ⟨v,n,rfl,rfl,rfl⟩) job.post.model.src

end DCH.Unified.Merger.PhysMergerFinal.Finish
