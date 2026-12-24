module
public import DCH.Unified.Merger.SpineFront.OuterCache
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
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f (low s) owned ext x a lo hi rows l r)

variable {dst : Heap} {vs : List Loc}
  (change : guardChange x a lo hi flip xs ext dst root vs)
variable {base g : Heap} {tab : IncidentTable} (live : ViewGraph x root base g tab)
  (ov : SpineOverlay x g h) {v : Loc}
def revised (x : Data) (a : Anchors) (lo hi v : Loc) :=
  if v = a.pivot then single x a lo hi else v

include post live ov change
theorem PostSlab.record_after (edit : PerturbedEdit I K b p xs J G flip)
    (mv : v ∈ x.all) (alive : flip = true ∨ v ≠ a.pivot) :
    dst.lookup (tab v).addr = some (incidentRow (tab v)) := by
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  have inc {i} (m : i ∈ laneIds x) : (tab v).addr ≠ i := fun e =>
    live.placed.fresh _ (List.mem_toFinset.mpr mv) (e.symm ▸ lane_base live m)
  have out := index_off live mv
  have no : (tab v).addr ∉ cutKeys x := fun q => out
    (.tail _ (List.mem_append_left _ (List.mem_append_right _ q)))
  have rd := (post.indexed live ov mv).record
  unfold guardChange at change
  cases flip
  · rw [ite_eq_right (by decide),(post.plan edit).side] at change
    obtain ⟨patch,k,idx,e,_,step,dis,cells,rfl,_,ready,ends⟩ := change
    have ni : (tab v).addr ≠ idx.addr := by
      rw [post.idx_addr step cells live ov]
      exact mt (live.placed.inj _ (List.mem_toFinset.mpr mv) _ (List.mem_toFinset.mpr mp))
        (alive.resolve_left (by decide))
    have free : (tab v).addr ∉ patch := fun hit => dis _ hit (post.incident_live live ov step mv)
    have avoid {z : Loc} (mz : z ∈ [lo,a.pivot,hi]) : Avoids (tab v).addr (pins z) :=
      let mem := inAll (anchor_lane post.near mz)
      ⟨inc (loc_key mem),inc (node_key mem)⟩
    have fresh (z) (mz : z ∈ vs) : Avoids (tab v).addr (pins z) :=
      avoid_live free ⟨ready.assets.loc mz,ready.tagged.mem mz⟩
    rw [post.repair_read live no,spliced,
      (caps ends).away (avoid (z:=lo) (by simp)) (avoid (z:=hi) (by simp)) fresh,
      Finmap.lookup_union_right free,stripped,Anchors.rest,Finmap.lookup_erase_ne (inc (loc_key mp)),
      Finmap.lookup_erase_ne (inc (cache_key mp)),Finmap.lookup_erase_ne (inc (node_key mp)),
      Finmap.lookup_erase_ne ni,step.same (fun e => out (List.mem_cons.mpr (.inl e))) no,rd]
  rw [ite_eq_left rfl] at change
  obtain ⟨_,_,_,_,_,_,drop,rfl⟩ := change
  rw [post.repair_read live no,drop.same (fun e => out (List.mem_cons.mpr (.inl e))) no,lowered,flipHeap,Finmap.lookup_insert_of_ne _ (inc (loc_key mp)),
    Finmap.lookup_insert_of_ne _ (inc (node_key mp)),Finmap.lookup_insert_of_ne _ (inc (cache_key mp)),rd]

theorem PostSlab.current_cache (edit : PerturbedEdit I K b p xs J G flip)
    (mv : v ∈ x.all) (alive : flip = true ∨ v ≠ a.pivot) : LiveCache dst v := by
  by_cases ne : v ≠ a.pivot
  · obtain ⟨q,rd,ptr⟩ := (post.cache mv).2
    exact ⟨_,(post.original_cache change live ov edit mv ne).trans
      ((post.exterior.cache _ mv).symm.trans rd),ptr⟩
  obtain rfl := alive.resolve_right ne
  rw [guardChange,ite_eq_left rfl] at change
  obtain ⟨_,_,_,_,rd,_,drop,rfl⟩ := change
  obtain ⟨_,lk,ptr⟩ := post.flip_cache rd mv
  rw [←drop.lane_lookup live.graph (cache_key mv)] at lk
  obtain ⟨_,read,eq,_⟩ := repair_stable _ lo a.pivot hi vs _ _ lk
  exact ⟨_,read,eq.trans ptr⟩

end DCH.Unified.Merger.SpineFront
