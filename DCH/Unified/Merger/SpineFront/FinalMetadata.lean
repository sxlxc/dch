module
public import DCH.Unified.Merger.SpineFront.Edited
public import DCH.Unified.Merger.SpineFront.LocatorStage
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane Crossing
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s t : FrontMem}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
  (out : Edited root I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l r vs)
include out
theorem Edited.nodes (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ d, ∀ v ∈ data.lane d, LocatorData ext d v := by
  obtain ⟨_,_,_,_,_,_,live,ov,guard,_,log⟩ := out.audit
  obtain ⟨_,_,post,change⟩ := guard.slab
  obtain ⟨pre,tail,span,now⟩ := guard.model.span
  intro d v mv
  by_cases e : d = b
  · subst d
    by_cases fresh : v ∈ vs
    · exact post.fresh_metadata change live ov log edit (guard.locations edit mv).2.1 fresh
    have rem : v ∈ (pre ++ [lo]) ++ hi :: tail := by simp [now] at mv;simp;tauto
    apply post.old_metadata change live ov log edit _ (mem_remaining.mp
      (outside_span live.graph span rem)).2
    simp at rem; simp [span]; tauto
  have other : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  rw [other,guard.model.other,←other] at mv
  apply post.old_metadata change live ov log edit mv
  rintro rfl
  exact e ((lane_side live.graph mv).symm.trans (lane_side live.graph (b:=b) (by simp [span])))

end DCH.Unified.Merger.SpineFront
