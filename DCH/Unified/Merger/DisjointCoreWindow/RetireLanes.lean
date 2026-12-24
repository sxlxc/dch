module
public import DCH.Unified.Merger.DisjointCoreWindow.RetireTrace
public import DCH.Unified.Merger.DisjointCoreWindow.SearchBounds
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open SideQueue CutList TaggedLane DisjointCoreTwoPhase
variable {s t v : Store R_win 10} {x data : Data} {f : Heap} {zs : List SiteData}
  {r : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc}

theorem site_subset (out : EditWindow r I J K G b flip p xs u u' f x data a lo hi zs v s) :
    (side zs b).flatMap SiteData.ids ⊆ siteRows x := by
  obtain ⟨_,_,_,_,_,_,_,route,_⟩ := out.routed.result
  intro i m
  obtain ⟨z,mz,hit⟩ := List.mem_flatMap.mp m
  obtain ⟨y,my,_,rfl⟩ := mem_side.mp mz
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp (route.order.subset my)
  exact List.mem_flatMap.mpr ⟨q,(List.mem_filter.mp mq).1,hit⟩

theorem lane_safe (out : EditWindow r I J K G b flip p xs u u' f x data a lo hi zs v s)
    (d : Bool) (q : Loc) (m : q ∈ data.lane d) : Safe x s.heap q := by
  have e := out.edit
  cases flip
  · change ReplacementSides _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ at e
    obtain ⟨_,_,_,_,_,_,_,_,lanes,_⟩ := e.result
    exact ((lanes.protectedPaths d).2.2 q m).2
  obtain ⟨_,dem⟩ : u' = u ∧ DemotionSides r I J K G b p xs u f x data a lo hi zs v s := e
  obtain ⟨_,_,_,_,_,_,lanes,_⟩ := dem.result
  exact ((lanes.protectedPaths d).2.2 q m).2

theorem Stationary.paths (st : Stationary x data r b a lo hi zs f v s t)
    (out : EditWindow r I J K G b flip p xs u u' f x data a lo hi zs v s) (d : Bool) :
    (data.lane d).map Loc.point = source J G d ∧
      (∃ j, Tagged t.heap (data.lane d) j) ∧ ∀ q ∈ data.lane d, Live t.heap q := by
  obtain ⟨pts,⟨j,path⟩,rows⟩ := out.routed.paths d
  have keep := st.released.2.2
  refine ⟨pts,⟨j,path.move fun q m => keep _ fun hit =>
    (lane_safe out d q m _ (site_subset out hit)).1 rfl⟩,?_⟩
  intro q m
  have off := lane_safe out d q m
  obtain ⟨⟨c,rc,six⟩,rec_,⟨w,rd,inc,cut⟩,lk⟩ := rows q m
  exact ⟨⟨c,(keep _ fun hit => (off _ (site_subset out hit)).2.1 rfl).trans rc,six⟩,
    rec_,⟨w,(keep _ fun hit => (off _ (site_subset out hit)).2.2.1 rfl).trans rd,inc,cut⟩,
    (keep _ fun hit => (off _ (site_subset out hit)).2.2.2 w rd inc).trans lk⟩

theorem Stationary.release_cost (st : Stationary x data r b a lo hi zs f v s t)
    (out : EditWindow r I J K G b flip p xs u u' f x data a lo hi zs v s)
    {P : Routine R_win 10} {work peak : ℕ} (run : P.Runs s t work peak) :
    ((side zs b).flatMap SiteData.ids).length ≤ work := by
  obtain ⟨_,graph⟩ := PacketSite.edit_graph out.edit
  obtain ⟨_,_,_,_,_,_,_,route,_⟩ := out.routed.result
  have both := routed_unique graph route
  rw [List.flatMap_append] at both
  have nd : ((side zs b).flatMap SiteData.ids).Nodup := by
    cases b
    · exact (List.nodup_append.mp both).1
    exact (List.nodup_append.mp both).2.1
  obtain ⟨_,_,call,time,_,gone,le,_,audit⟩ := audit run
  rw [← List.toFinset_card_of_nodup nd]
  refine (Finset.card_le_card ?_).trans (le.trans time)
  intro i m
  have key := st.released.2.1 i (List.mem_toFinset.mp m)
  exact audit i (.inl key.1) key.2

end DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
