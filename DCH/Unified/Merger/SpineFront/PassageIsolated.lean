module
public import DCH.Unified.Merger.SpineFront.GuardedRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)


include post
/-- A fresh row cannot be the pivot's original cut, even when that cut
was deleted during this edit. -/
theorem PostSlab.pivot_new {patch : Heap} (sep : patch.Disjoint ext)
    {i} (mi : i ∈ patch) : a.pivot.shortcut ≠ some i := by
  intro hit
  obtain ⟨_,rd,_⟩ := post.cut_access (anchor_lane post.near (by simp)) hit
  exact sep _ mi (Finmap.mem_of_lookup_eq_some rd)

theorem PostSlab.pivot_old {i} (mi : i ∈ laneIds x) : a.pivot.shortcut ≠ some i := by
  obtain ⟨_,_,_,live,_⟩ := post.input
  intro hit
  have mp := anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp)
  obtain ⟨c,mc,e⟩ := List.mem_map.mp (live.graph.shortcut _ (inAll mp) _ hit)
  exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_cons.mp
    live.graph.unique).2).1).2.2 _ mi _
      (List.mem_flatMap.mpr ⟨_,Cut.both mc,List.mem_cons_self⟩) e.symm

end DCH.Unified.Merger.SpineFront
