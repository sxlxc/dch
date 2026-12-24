module
public import DCH.Unified.Merger.SpineFront.OwnerPaths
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

include post live ov change
theorem PostSlab.via (edit : PerturbedEdit I K b p xs J G flip)
    (m : v ∈ x.all) (alive : flip = true ∨ v.node ≠ a.pivot.node) :
    Via dst v (tab v).addr := by
  unfold guardChange at change
  cases flip
  · rw [ite_eq_right (by decide),(post.plan edit).side] at change
    obtain ⟨patch,k,idx,e,_,step,dis,cells,rfl,_,_⟩ := change
    have eq := post.idx_addr step cells live ov
    have ne : v ≠ a.pivot := fun y => alive.resolve_left (by decide) (congrArg Loc.node y)
    have rem := post.remnant live ov step eq
    have mr := mem_remaining.mpr ⟨m,ne⟩
    obtain ⟨mn,node⟩ := rem.nodes v mr
    have position := rem.stored.loc mr
    have keep {i} (mem : i ∈ stripped a idx k) :
        (patch ∪ stripped a idx k).lookup i = k.lookup i := by
      simp only [stripped,Anchors.rest,Finmap.mem_erase] at mem
      rw [Finmap.lookup_union_right (fun hit => dis i hit mem.2.2.2.2),
        stripped,Anchors.rest,Finmap.lookup_erase_ne mem.1,Finmap.lookup_erase_ne mem.2.1,
        Finmap.lookup_erase_ne mem.2.2.1,Finmap.lookup_erase_ne mem.2.2.2.1]
    obtain ⟨_,nr,key⟩ := post.node_seven m
    obtain ⟨_,lr,inc,_⟩ := (post.indexed live ov m).loc
    have lane {i} (mi : i ∈ laneIds x) : k.lookup i = ext.lookup i :=
      (post.lane_read live step mi).trans (post.keep _ (List.mem_append_left _ mi)).symm
    refine Via.move ?_ (repair_stable _ _ _ _ _)
    refine Via.move ?_ stable_link
    refine ⟨⟨_,(keep mn).trans ((lane (node_key m)).trans nr),key⟩,
      ⟨_,(keep position).trans ((lane (loc_key m)).trans lr),inc⟩,Finmap.mem_union.mpr (.inr ?_)⟩
    have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
    have off {i} (mi : i ∈ laneIds x) : (tab v).addr ≠ i := fun h =>
      live.placed.fresh _ (List.mem_toFinset.mpr m) (h.symm ▸ lane_base live mi)
    simp only [stripped,Anchors.rest,Finmap.mem_erase,eq]
    exact ⟨off (loc_key mp),off (cache_key mp),off (node_key mp),
      mt (live.placed.inj _ (List.mem_toFinset.mpr m) _ (List.mem_toFinset.mpr mp)) ne,
      post.incident_live live ov step m⟩
  rw [ite_eq_left rfl] at change
  obtain ⟨_,_,_,_,rd,_,drop,rfl⟩ := change
  obtain ⟨⟨_,node,ptr⟩,⟨_,loc,idx⟩,inc⟩ := post.flip_via live ov rd m
  apply Via.move _ (repair_stable _ _ _ _ _)
  refine ⟨⟨_,(drop.lane_lookup live.graph (node_key m)).trans node,ptr⟩,
    ⟨_,(drop.lane_lookup live.graph (loc_key m)).trans loc,idx⟩,?_⟩
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp inc
  have off := index_off live m
  exact Finmap.mem_of_lookup_eq_some ((drop.same
    (fun e => off (List.mem_cons.mpr (.inl e)))
    (fun e => off (.tail _ (List.mem_append_left _ (List.mem_append_right _ e))))).trans lk)

end DCH.Unified.Merger.SpineFront
