module
public import DCH.Unified.Merger.SpineFront.FiveFront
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
  (out : PostFront root I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l r vs)
include out
/-- All removed identifiers are absent even on the combined output heap. -/
theorem PostFront.retirement :
    (∀ c ∈ obsolete x b a lo hi flip xs, ∀ i ∈ c.ids, i ∉ t.heap) ∧
    (flip = false → ∃ base g tab, ViewGraph x root base g tab ∧ SpineOverlay x g h ∧
      a.pivot.addr ∉ t.heap ∧ a.pivot.cache ∉ t.heap ∧ a.pivot.node ∉ t.heap ∧
      (tab a.pivot).addr ∉ t.heap) := by
  have sp := out.input
  obtain ⟨base,g,tab,old,new,live,ov,_,_,_,dis,keys⟩ := out.footprint.exact
  obtain ⟨_,_,post⟩ := out.slab
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  have free {i} (mem : i ∈ g) (off : i ∉ x.both.flatMap SiteData.ids)
      (gone : i ∈ cutLoss (obsolete x b a lo hi flip xs) ∨ i ∈ pivotLoss a flip tab) : i ∉ t.heap := by
    have m : i ∈ h := by rw [←Finmap.mem_keys,ov.keys,Finmap.mem_keys];exact mem
    have fresh : i ∉ new := fun n => Finset.disjoint_left.mp dis n
      (Finmap.mem_keys.mpr (Finmap.mem_union.mpr (.inl m)))
    rw [out.split.eq,Finmap.mem_union,Finmap.mem_union,keys]
    refine not_or.mpr ⟨?_,not_or.mpr ⟨by tauto,sp.sep _ m⟩⟩
    rw [←Finmap.mem_keys,out.keys,List.mem_toFinset]
    rintro hit
    obtain ⟨z,mz,mi⟩ := List.mem_flatMap.mp hit
    exact off (List.mem_flatMap.mpr ⟨_,(post.plain _ mz).1,mi⟩)
  have old_free {i} (key : i ∈ laneIds x ++ cutKeys x)
      (gone : i ∈ cutLoss (obsolete x b a lo hi flip xs) ∨ i ∈ pivotLoss a flip tab) : i ∉ t.heap := by
    apply free _ (archiveOff.old live.graph key).2 gone
    apply live.placed.old
    rw [←Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
    exact .tail _ (List.mem_append_left _ key)
  constructor
  · intro c mc i mi
    have old := List.mem_toFinset.mp (Finset.mem_filter.mp mc).1
    exact old_free (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,Cut.both old,mi⟩))
      (.inl (Finset.mem_biUnion.mpr ⟨_,mc,List.mem_toFinset.mpr mi⟩))
  intro del
  refine ⟨_,_,_,live,ov,old_free (List.mem_append_left _ (loc_key mp)) (.inr ?_),
    old_free (List.mem_append_left _ (cache_key mp)) (.inr ?_),
    old_free (List.mem_append_left _ (node_key mp)) (.inr ?_),
    free (Finmap.mem_of_lookup_eq_some (live.placed.rows _ (List.mem_toFinset.mpr mp)))
      (fun n => index_off live mp (.tail _ (List.mem_append_right _ n))) (.inr ?_)⟩
  all_goals simp [pivotLoss,del]

end DCH.Unified.Merger.SpineFront
