module
public import DCH.Unified.Merger.SpineFront.OwnerBridge
public import DCH.Unified.Merger.PhysMergerStep.Patch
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
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s t : Full}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
  (out : GuardedEdit root I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l r vs)

def archiveOff (x : Data) (root i : ℕ) := i ≠ root ∧ i ∉ x.both.flatMap SiteData.ids

theorem archiveOff.old {base : Heap} (graph : Graph x root base) {i}
    (m : i ∈ laneIds x ++ cutKeys x) : archiveOff x root i :=
  ⟨fun e => (List.nodup_cons.mp graph.unique).1 (List.mem_append_left _ (e ▸ m)),
    fun n => (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).2.2 _ m _ n rfl⟩

include out
theorem GuardedEdit.fresh (edit : PerturbedEdit I K b p xs J G flip) :
    vs.map Loc.point = packet flip b xs ∧
      ∀ v ∈ vs, archiveOff x root v.cache ∧ archiveOff x root v.addr ∧ archiveOff x root v.node := by
  obtain ⟨_,before,post,change⟩ := out.slab
  obtain ⟨base,g,tab,live,ov⟩ := post.input
  unfold guardChange at change
  cases flip
  · rw [ite_eq_right (by decide),(post.plan edit).side] at change
    obtain ⟨patch,dst,idx,e,m,step,dis,cells,eq,_,ready,ends⟩ := change
    have safe (i) (mi : i ∈ patch) : archiveOff x root i := by
      have final : i ∈ ext := by
        rw [eq,←Finmap.mem_keys,Passage.complete_keys,spliced,linked_keys,Finmap.mem_keys]
        exact Finmap.mem_union.mpr (.inl mi)
      have no : i ∉ owned := fun hit => (rows_disjoint_union_right.mp out.split.sep).1 _ hit final
      have miss (n : i = root ∨ i ∈ x.both.flatMap SiteData.ids) : False := by
        have old : i ∈ base := by
          rw [←Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
          exact List.mem_cons.mpr (n.imp_right (List.mem_append_right _))
        have mb : i ∈ before := by
          apply Or.resolve_left _ no
          rw [←Finmap.mem_union,←Finmap.mem_keys,post.domain,ov.keys,Finmap.mem_keys]
          exact live.placed.old old
        obtain ⟨_,lk⟩ := Finmap.mem_iff.mp mb
        have off : i ∉ cutKeys x := by
          intro key
          have bad := archiveOff.old live.graph (List.mem_append_right _ key)
          exact n.elim bad.1 bad.2
        obtain ⟨_,rd,_⟩ := step.carry off lk
        exact dis _ mi (Finmap.mem_of_lookup_eq_some rd)
      exact ⟨fun n => miss (.inl n),fun n => miss (.inr n)⟩
    refine ⟨by rw [ready.points,(post.plan edit).side],fun v mv => ?_⟩
    obtain ⟨_,lk,_⟩ := (ready.assets _ mv).1
    exact ⟨safe _ (Finmap.mem_of_lookup_eq_some lk),safe _ (ready.assets.loc mv),
      safe _ (ready.tagged.mem mv)⟩
  rw [ite_eq_left rfl] at change
  obtain ⟨_,_,_,_,_,rfl,_,_⟩ := change
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  refine ⟨(post.plan edit).lower rfl,fun v mv => ?_⟩
  obtain rfl := List.mem_singleton.mp mv
  change archiveOff x root a.pivot.cache ∧ archiveOff x root a.pivot.addr ∧ archiveOff x root a.pivot.node
  exact ⟨archiveOff.old live.graph (List.mem_append_left _ (cache_key mp)),
    archiveOff.old live.graph (List.mem_append_left _ (loc_key mp)),
    archiveOff.old live.graph (List.mem_append_left _ (node_key mp))⟩

theorem GuardedEdit.patch (edit : PerturbedEdit I K b p xs J G flip) :
    Nonempty (PhysMergerStep.PatchRows (data.lane b) lo hi flip b xs) := by
  obtain ⟨pre,tail,_,eq⟩ := out.model.span
  exact ⟨pre,lo,vs,hi,tail,by simp [eq],rfl,(out.fresh edit).1,rfl⟩

end DCH.Unified.Merger.SpineFront
