module
public import DCH.Unified.Merger.SpineFront.FinalFresh
public import DCH.Unified.Merger.SpineFront.JoinedPatch
public import DCH.Unified.Merger.SpineFront.Metadata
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
open Crossing Sweep
variable {k : Heap} {ws : Port → Word}
  (log : StageLog x root lo a.pivot hi flip tab ws dst k (ids rows))

theorem LocatorData.repair {d} (md : LocatorData dst d v) (lo pivot hi : Loc) (vs : List Loc) :
    LocatorData (Passage.complete dst lo pivot hi vs) d v := by
  unfold Passage.complete Passage.patch Passage.update repaired retarget
  exact (((md.write _ 8 _ (by decide)).write _ 9 _ (by decide)).write _ 8 _ (by decide)).write _ 9 _ (by decide)

include post live ov in
theorem PostSlab.metadata {d} (m : v ∈ x.lane d) : LocatorData ext d v := by
  have all := inAll m
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨side,_,_,_,_,_,lk⟩ := (live.graph.lanes d).cells _ hi
  exact ⟨_,(post.keep _ (List.mem_append_left _ (loc_key all))).trans
    (view_read live ov all (live.placed.loc _ (List.mem_toFinset.mpr all) _ lk)),
    rfl,congrArg TieBookWrapper.bit side,rfl,rfl⟩

include post live ov change log
theorem PostSlab.old_metadata (edit : PerturbedEdit I K b p xs J G flip) {d}
    (m : v ∈ x.lane d) (ne : v ≠ a.pivot) : LocatorData k d v := by
  have mv := inAll m
  have md := post.metadata live ov m
  apply LocatorData.move (h:=dst) _ (log.read live.graph
    (archiveOff.old live.graph (List.mem_append_left _ (loc_key mv)))
    (fun _ hit => (writes_off live hit).2.2.2 (List.mem_map_of_mem mv)))
  unfold guardChange at change
  cases flip
  · rw [ite_eq_right (by decide),(post.plan edit).side] at change
    obtain ⟨patch,z,idx,e,_,step,dis,cells,rfl,_,ready,ends⟩ := change
    have join := post.join step cells dis ready ends
    have rem := mem_remaining.mpr ⟨mv,ne⟩
    have mem := join.old.stored.loc rem
    apply LocatorData.repair
    apply LocatorData.link _ join.ends (join.old.apart _ join.left _ rem).symm
      (fun _ n => (join.old_away mem n).2)
    apply md.move
    simp only [stripped,Anchors.rest,Finmap.mem_erase] at mem
    rw [Finmap.lookup_union_right (fun hit => dis _ hit mem.2.2.2.2),
      stripped,Anchors.rest,Finmap.lookup_erase_ne mem.1,Finmap.lookup_erase_ne mem.2.1,
      Finmap.lookup_erase_ne mem.2.2.1,Finmap.lookup_erase_ne mem.2.2.2.1,
      post.lane_read live step (loc_key mv),post.keep _ (List.mem_append_left _ (loc_key mv))]
  rw [ite_eq_left rfl] at change
  obtain ⟨_,_,_,_,_,_,drop,rfl⟩ := change
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  apply LocatorData.repair
  apply md.move
  rw [drop.lane_lookup live.graph (loc_key mv),lowered,flipHeap,Finmap.lookup_insert_of_ne _ ((live.graph.separate mv mp).2 ne).1,
    Finmap.lookup_insert_of_ne _ (node_apart live.graph mv mp).1,
    Finmap.lookup_insert_of_ne _ (live.graph.separate mv mp).1]

theorem PostSlab.fresh_metadata (edit : PerturbedEdit I K b p xs J G flip)
    (off : archiveOff x root v.addr) (m : v ∈ vs) : LocatorData k b v := by
  have mp := anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp)
  have side := lane_side live.graph mp
  unfold guardChange at change
  cases flip
  · rw [ite_eq_right (by decide),side] at change
    obtain ⟨patch,z,idx,e,_,step,dis,cells,rfl,_,ready,ends⟩ := change
    have join := post.join step cells dis ready ends
    have mem := ready.assets.loc m
    apply LocatorData.move _ (log.read live.graph off ?_)
    · apply LocatorData.repair
      apply LocatorData.link _ join.ends (join.new_away mem join.left).2
        (fun w n => (ready.separate w n v m).symm)
      obtain ⟨_,lk,ptr,base,tag,node⟩ := ready.pointers.rows v m
      exact ⟨_,TieBookWrapper.leftRead lk,base,by rw [tag,side],node,ptr⟩
    rintro _ ⟨u,mu,⟨eq,_⟩|⟨eq,_⟩⟩
    · exact dis _ (eq ▸ mem) (post.lane_live live ov step (node_key mu))
    exact dis _ (eq ▸ mem) (post.incident_live live ov step mu)
  rw [ite_eq_left rfl] at change
  obtain ⟨_,_,_,_,rd,rfl,drop,rfl⟩ := change
  obtain rfl := List.mem_singleton.mp m
  apply LocatorData.move _ (log.read live.graph off
    (fun _ hit => (writes_off live hit).2.2.2 (List.mem_map_of_mem (a:=a.pivot) (inAll mp))))
  apply LocatorData.repair
  obtain ⟨_,lk,base,tag,node,ptr⟩ := post.metadata live ov mp
  cases Option.some.inj (lk.symm.trans rd.locator)
  exact ⟨_,(drop.lane_lookup live.graph (loc_key (inAll mp))).trans (Finmap.lookup_insert _),base,tag,node,ptr⟩

end DCH.Unified.Merger.SpineFront
