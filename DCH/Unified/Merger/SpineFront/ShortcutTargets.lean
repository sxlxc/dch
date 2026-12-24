module
public import DCH.Unified.Merger.SpineFront.Edited
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane Crossing Sweep CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s t : FrontMem}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
  (out : Edited root I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l r vs)

include out
theorem Edited.marked (edit : PerturbedEdit I K b p xs J G flip) :
    (∃ us : List Loc, vs = us.map (assigned x lo a.pivot hi)) ∧
    vs.map Loc.point = packet flip b xs := by
  obtain ⟨_,_,_,_,_,_,_,_,guard,_⟩ := out.audit
  obtain ⟨_,_,post,change⟩ := guard.slab
  unfold guardChange at change
  cases flip
  · rw [ite_eq_right (by decide),(post.plan edit).side] at change
    obtain ⟨_,_,_,_,_,_,_,_,_,_,ready,_⟩ := change
    exact ⟨ready.marked,(post.plan edit).side ▸ ready.points⟩
  rw [ite_eq_left rfl] at change
  obtain ⟨_,_,_,_,_,rfl,_,_⟩ := change
  exact ⟨⟨[lowerLoc a.pivot],rfl⟩,(post.plan edit).lower rfl⟩

theorem Edited.targets (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ d, ∀ v ∈ data.lane d, ∀ i ∈ v.shortcut, ∃ k ∈ data.cuts d, k.addr = i := by
  obtain ⟨_,_,_,_,_,_,_,_,guard,_⟩ := out.audit
  obtain ⟨_,_,post,_⟩ := guard.slab
  obtain ⟨marked,pts⟩ := out.marked edit
  exact guard.model.targets post edit pts marked

end DCH.Unified.Merger.SpineFront
