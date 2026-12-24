module
public import DCH.Unified.Merger.SpineFront.CachePayload
public import DCH.Unified.Merger.SpineFront.LocatorCurrent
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
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : Machine}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f (low s) owned ext x a lo hi rows l r)
  {dst : Heap} {vs : List Loc}
  (change : guardChange x a lo hi flip xs ext dst root vs)
  {base g : Heap} {tab : IncidentTable} (live : ViewGraph x root base g tab)
  (ov : SpineOverlay x g h) {v : Loc}
  {k : Heap} {ws : Port → Word}
  (log : StageLog x root lo a.pivot hi flip tab ws dst k (ids rows))

def LaneEntry (dst k : Heap) (d : Bool) (v : Loc) :=
  PayloadAt k d v ∧ k.lookup v.addr = dst.lookup v.addr

include post change live ov log
theorem PostSlab.fresh_entry (edit : PerturbedEdit I K b p xs J G flip)
    (off : archiveOff x root v.cache ∧ archiveOff x root v.addr) (m : v ∈ vs) :
    LaneEntry dst k b v := by
  have mp := anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp)
  have side := lane_side live.graph mp
  unfold guardChange at change
  cases flip
  · rw [ite_eq_right (by decide),side] at change
    obtain ⟨patch,z,idx,e,_,step,dis,cells,rfl,_,ready,ends⟩ := change
    have join := post.join step cells dis ready ends
    have carry {i} (mi : i ∈ patch) (safe : archiveOff x root i) :
        k.lookup i = (Passage.complete (spliced patch a idx z lo hi e) lo a.pivot hi vs).lookup i := by
      apply log.read live.graph safe
      rintro _ ⟨u,mu,⟨rfl,_⟩|⟨rfl,_⟩⟩
      · exact dis _ mi (post.lane_live live ov step (node_key mu))
      exact dis _ mi (post.incident_live live ov step mu)
    obtain ⟨sd,virt,lk⟩ := ready.pointers.info v m
    have mc := Finmap.mem_of_lookup_eq_some lk
    refine ⟨?_,carry (ready.assets.loc m) off.2⟩
    unfold PayloadAt
    rw [carry mc off.1]
    apply PayloadAt.repair
    refine ⟨sd.trans side,virt,_,?_,fun _ _ => rfl⟩
    rw [spliced,join.ends.away (join.new_away mc join.left) (join.new_away mc join.right)
      (ready.avoid m)]
    exact TieBookWrapper.leftRead lk
  rw [ite_eq_left rfl] at change
  obtain ⟨_,_,_,_,rd,rfl,drop,rfl⟩ := change
  obtain rfl := List.mem_singleton.mp m
  refine ⟨?_,log.read live.graph off.2
    (fun _ hit => (writes_off live hit).2.2.2 (List.mem_map_of_mem (a:=a.pivot) (inAll mp)))⟩
  unfold PayloadAt
  rw [log.read live.graph off.1
    (fun _ hit => (writes_off live hit).2.2.1 (List.mem_map_of_mem (a:=a.pivot) (inAll mp)))]
  obtain ⟨side,virt,row,lk,fields⟩ := post.demoted_payload live ov edit rd
  exact (show PayloadAt _ b (single x a lo hi) from
    ⟨side,virt,row,(drop.lane_lookup live.graph (cache_key (inAll mp))).trans lk,fields⟩).repair _ _ _ _

theorem PostSlab.old_entry (edit : PerturbedEdit I K b p xs J G flip)
    {d} (mv : v ∈ x.lane d) (ne : v ≠ a.pivot) : LaneEntry dst k d v := by
  refine ⟨?_,log.read live.graph
    (archiveOff.old live.graph (List.mem_append_left _ (loc_key (inAll mv))))
    (fun _ hit => (writes_off live hit).2.2.2 (List.mem_map_of_mem (inAll mv)))⟩
  unfold PayloadAt
  rw [post.outer_cache change live ov log edit (inAll mv) ne]
  exact old_payload live ov mv

end DCH.Unified.Merger.SpineFront
