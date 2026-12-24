module
public import DCH.Unified.Merger.SpineFront.FreePivot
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

variable {dst base g : Heap} {tab : IncidentTable} {gone : Finset Cut} {v : Loc}
  (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
  (drop : DroppedCut root x b gone ext dst)

include post live ov drop
theorem PostSlab.survives
    (mp : a.pivot ∈ x.all) (mv : v ∈ x.all) (ne : v ≠ a.pivot) :
    (pins v).live (stripped a (tab a.pivot) dst) := by
  have nd := live.graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have off (w) (m : w ∈ x.all) (z) (n : z ∈ x.all) :=
    nd.2.1.1.2.2 _ (List.mem_append_left _ (List.mem_map_of_mem m)) _ (List.mem_map_of_mem n)
  have diff (w) (m : w ∈ x.all) (z) (n : z ∈ x.all) :=
    nd.2.1.1.2.2 _ (List.mem_append_right _ (List.mem_map_of_mem m)) _ (List.mem_map_of_mem n)
  have loc : v.addr ≠ a.pivot.addr := fun e =>
    ne (List.inj_on_of_nodup_map nd.2.1.1.1.1 mv mp e)
  have node : v.node ≠ a.pivot.node := fun e => ne ((nodeInj live.graph mv mp).mp e)
  have fresh {i} (m : i ∈ x.all.map Loc.addr ++ x.all.map Loc.cache ++ x.all.map Loc.node) :
      i ≠ (tab a.pivot).addr := by
    have mem : i ∈ base := by
      rw [← Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
      exact .tail _ (List.mem_append_left _ (List.mem_append_left _ m))
    exact fun e => live.placed.fresh _ (List.mem_toFinset.mpr mp) (e ▸ mem)

  simp only [Pair.live,pins,stripped,Anchors.rest,Finmap.mem_erase]
  exact ⟨⟨loc,(live.graph.separate mv mp).1,off _ mv _ mp,
    fresh (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem mv))),
    post.lane_live live ov drop (loc_key mv)⟩,
    (off _ mp _ mv).symm,(diff _ mp _ mv).symm,node,
    fresh (List.mem_append_right _ (List.mem_map_of_mem mv)),post.lane_live live ov drop (node_key mv)⟩

theorem PostSlab.survivors
    :
    (pins lo).live (stripped a (tab a.pivot) dst) ∧
      (pins hi).live (stripped a (tab a.pivot) dst) := by
  obtain ⟨l,r,span⟩ := post.near.span
  have sub : x.lane b ⊆ x.all := fun _ m => inAll m
  have nd := live.graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have simple : (x.lane b).Nodup := by
    have all := List.Nodup.of_map Loc.addr nd.2.1.1.1.1
    cases b
    · exact (List.nodup_append.mp all).1
    exact (List.nodup_append.mp all).2.1
  rw [span] at simple
  have triple := (List.nodup_append.mp simple).2.1
  have first := (List.nodup_cons.mp triple).1
  have second := (List.nodup_cons.mp (List.nodup_cons.mp triple).2).1
  have mp : a.pivot ∈ x.all := sub (by simp [span])
  exact ⟨post.survives live ov drop mp (sub (by simp [span])) (fun e => first (by rw [e];simp)),
    post.survives live ov drop mp (sub (by simp [span])) (fun e => second (by rw [e];simp))⟩

theorem PostSlab.node_ptr (m : v ∈ [lo,hi]) :
    ∃ row, (stripped a (tab a.pivot) dst).lookup v.addr = some row ∧ row 5 = .ptr v.node := by
  obtain ⟨left,right⟩ := post.survivors live ov drop
  have mem : v.addr ∈ stripped a (tab a.pivot) dst := by
    simp at m
    rcases m with rfl|rfl
    · exact left.1
    exact right.1
  simp only [stripped,Anchors.rest,Finmap.mem_erase] at mem
  obtain ⟨row,lk,_,node,_⟩ := post.fields live ov drop
    (anchor_lane post.near (show v ∈ [lo,a.pivot,hi] by simp at m ⊢;tauto))
  exact ⟨row,by rw [stripped,Anchors.rest,Finmap.lookup_erase_ne mem.1,
    Finmap.lookup_erase_ne mem.2.1,Finmap.lookup_erase_ne mem.2.2.1,
    Finmap.lookup_erase_ne mem.2.2.2.1,lk],node⟩

end DCH.Unified.Merger.SpineFront
