module
public import DCH.Unified.Merger.SpineFront.OuterWalk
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

variable {dst : Heap} {vs : List Loc}
  (change : guardChange x a lo hi flip xs ext dst root vs)
variable {base g : Heap} {tab : IncidentTable} (live : ViewGraph x root base g tab)
  (ov : SpineOverlay x g h) {v : Loc}
include post live
theorem PostSlab.repair_read {i} (off : i ∉ cutKeys x) (k : Heap) (vs : List Loc) :
    (Passage.complete k lo a.pivot hi vs).lookup i = k.lookup i := by
  have no {w} (m : w ∈ [lo,a.pivot,hi]) : w.shortcut ≠ some i := by
    intro hit
    obtain ⟨c,mc,e⟩ := List.mem_map.mp (live.graph.shortcut _ (inAll (anchor_lane post.near m)) _ hit)
    exact off (List.mem_flatMap.mpr ⟨_,Cut.both mc,e ▸ List.mem_cons_self⟩)
  rw [Passage.complete,Passage.patch_ne (no (w:=a.pivot) (by simp))]
  unfold repaired retarget
  rw [updField_lookup_ne _ _ (fun e => no (w:=lo) (by simp) (guardTarget_eq_some.mp e).2),
    updField_lookup_ne _ _ (fun e => no (w:=hi) (by simp) (guardTarget_eq_some.mp e).2)]

include change ov
theorem PostSlab.original_cache (edit : PerturbedEdit I K b p xs J G flip)
    (mv : v ∈ x.all) (ne : v ≠ a.pivot) : dst.lookup v.cache = h.lookup v.cache := by
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  have off : v.cache ∉ cutKeys x := fun m =>
    (List.nodup_append.mp (List.nodup_append.mp (List.nodup_cons.mp
      live.graph.unique).2).1).2.2 _ (cache_key mv) _ m rfl
  have loc := (live.graph.separate mp mv).1.symm
  have node := (node_apart live.graph mv mp).2
  have cache := ((live.graph.separate mv mp).2 ne).2
  unfold guardChange at change
  cases flip
  · rw [ite_eq_right (by decide),(post.plan edit).side] at change
    obtain ⟨patch,k,idx,e,_,step,dis,cells,rfl,_,ready,ends⟩ := change
    have ni : v.cache ≠ idx.addr := by
      rw [post.idx_addr step cells live ov]
      exact fun e => live.placed.fresh _ (List.mem_toFinset.mpr mp) (e ▸ lane_base live (cache_key mv))
    have free : v.cache ∉ patch := fun hit => dis _ hit (post.lane_live live ov step (cache_key mv))
    have avoid {z : Loc} (mz : z ∈ [lo,a.pivot,hi]) : Avoids v.cache (pins z) :=
      let mem := inAll (anchor_lane post.near mz)
      ⟨(live.graph.separate mem mv).1.symm,(node_apart live.graph mv mem).2⟩
    have fresh (z) (mz : z ∈ vs) : Avoids v.cache (pins z) :=
      avoid_live free ⟨ready.assets.loc mz,ready.tagged.mem mz⟩
    rw [post.repair_read live off,spliced,
      (caps ends).away (avoid (z:=lo) (by simp)) (avoid (z:=hi) (by simp)) fresh,
      Finmap.lookup_union_right free,stripped,Anchors.rest,Finmap.lookup_erase_ne loc,
      Finmap.lookup_erase_ne cache,Finmap.lookup_erase_ne node,Finmap.lookup_erase_ne ni]
    exact post.lane_read live step (cache_key mv)
  rw [ite_eq_left rfl] at change
  obtain ⟨_,_,_,_,_,_,drop,rfl⟩ := change
  rw [post.repair_read live off,drop.lane_lookup live.graph (cache_key mv),lowered,flipHeap,Finmap.lookup_insert_of_ne _ loc,
    Finmap.lookup_insert_of_ne _ node,Finmap.lookup_insert_of_ne _ cache,post.exterior.cache _ mv]

end DCH.Unified.Merger.SpineFront
