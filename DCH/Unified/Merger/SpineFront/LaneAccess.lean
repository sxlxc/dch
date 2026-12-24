module
public import DCH.Unified.Merger.SpineFront.PacketRun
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

variable {dst base g : Heap} {tab : IncidentTable} {gone : Finset Cut}
  (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
  (drop : DroppedCut root x b gone ext dst)

theorem DroppedCut.same {i : ℕ} (step : DroppedCut root x b gone ext dst)
    (hr : i ≠ root) (mc : i ∉ cutKeys x) : dst.lookup i = ext.lookup i := by
  rcases step with ⟨_,rfl⟩|⟨c,pre,tail,span,_,rfl⟩
  · rfl
  apply CutList.away hr
  rw [←span]
  intro hit
  obtain ⟨z,m,n⟩ := List.mem_flatMap.mp hit
  exact mc (List.mem_flatMap.mpr ⟨_,Cut.both m,n⟩)

theorem DroppedCut.lane_lookup (graph : Graph x root base)
    (step : DroppedCut root x b gone ext dst) {i : ℕ} (m : i ∈ laneIds x) :
    dst.lookup i = ext.lookup i :=
  step.same (lane_away graph i m).1 (fun hit =>
    (List.nodup_append.mp (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).1).2.2
      _ m _ hit rfl)

include live
theorem lane_base {i : ℕ} (m : i ∈ laneIds x) : i ∈ base := by
  rw [←Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
  exact .tail _ (List.mem_append_left _ (List.mem_append_left _ m))

include post drop
theorem PostSlab.lane_read {i : ℕ} (m : i ∈ laneIds x) :
    dst.lookup i = h.lookup i := by
  have sep := (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_cons.mp live.graph.unique).2).1).2.2
  exact (drop.same (lane_away live.graph _ m).1 (fun e => sep _ m _ e rfl)).trans
    (post.keep _ (List.mem_append_left _ m))

include ov
theorem PostSlab.lane_live {i : ℕ} (m : i ∈ laneIds x) : i ∈ dst := by
  have mem : i ∈ h := by
    rw [←Finmap.mem_keys,ov.keys,Finmap.mem_keys];exact live.placed.old (lane_base live m)
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp mem
  exact Finmap.mem_of_lookup_eq_some ((post.lane_read live drop m).trans lk)

theorem PostSlab.incident_live {v : Loc} (mv : v ∈ x.all) : (tab v).addr ∈ dst := by
  have mem := List.mem_toFinset.mpr mv
  have fresh := live.placed.fresh _ mem
  rw [←Finmap.mem_keys,live.graph.cover,List.mem_toFinset,Data.ids,List.mem_cons,List.mem_append,
    List.mem_append,not_or,not_or,not_or] at fresh
  have all : (tab v).addr ∈ (owned ∪ ext) := by
    rw [←Finmap.mem_keys,post.domain,ov.keys,live.placed.keys]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,mem,rfl⟩)
  suffices hit : (tab v).addr ∈ ext by
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp hit
    exact Finmap.mem_of_lookup_eq_some ((drop.same fresh.1 fresh.2.1.2).trans lk)
  apply (Finmap.mem_union.mp all).resolve_left
  obtain ⟨_,_,div⟩ := post.detached
  rw [←Finmap.mem_keys,div.keys,List.mem_toFinset]
  intro hit
  obtain ⟨z,m,n⟩ := List.mem_flatMap.mp hit
  exact fresh.2.2 (List.mem_flatMap.mpr ⟨z,(post.plain z m).1,n⟩)

theorem PostSlab.fields {v : Loc} (mv : v ∈ x.lane b) :
    ∃ row, dst.lookup v.addr = some row ∧ row 2 = .ptr v.cache ∧
      row 5 = .ptr v.node ∧ row 6 = .ptr (tab v).addr := by
  have all := inAll mv
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mv
  obtain ⟨_,_,_,_,_,_,lk⟩ := (live.graph.lanes b).cells _ hi
  exact ⟨_,(post.lane_read live drop (loc_key all)).trans
    (view_read live ov all (live.placed.loc _ (List.mem_toFinset.mpr all) _ lk)),rfl,rfl,rfl⟩

end DCH.Unified.Merger.SpineFront
