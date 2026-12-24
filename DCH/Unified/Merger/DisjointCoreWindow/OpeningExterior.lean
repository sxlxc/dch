module
public import DCH.Unified.Merger.DisjointCoreWindow.OpeningSplit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.Opening
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open FingerTree24Mut (Step)
open PacketSite
open Cursor (At keys)
open SplitterFast (fastSplitter K_step)
open FingerTree24SplitJoin (Rep)

open SideQueue RetireQueue CutList TaggedLane ArchivePath
variable {s t q v : Mem} {x data : Data} {f h g : Heap} {zs ys : List SiteData}
  {r m : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc} {gone : Finset ℕ}

theorem paths (out : GuardedEdit r I J K G b flip p xs u u' f x data a lo hi zs v q s)
    (log : Effect s.heap t.heap (side zs (!b)) gone) (d : Bool) :
    (data.lane d).map Loc.point = source J G d ∧
      (∃ j, Tagged t.heap (data.lane d) j) ∧ ∀ z ∈ data.lane d, Live t.heap z := by
  obtain ⟨pts,⟨j,path⟩,rows⟩ := out.edit.routed.paths d
  obtain ⟨_,_,_,_,_,_,_,route,_⟩ := out.edit.routed.result
  have sub : (side zs (!b)).flatMap SiteData.ids ⊆ siteRows x := by
    intro i m
    obtain ⟨z,mz,hit⟩ := List.mem_flatMap.mp m
    obtain ⟨y,my,_,rfl⟩ := mem_side.mp mz
    obtain ⟨l,ml,rfl⟩ := List.mem_map.mp (route.order.subset my)
    exact List.mem_flatMap.mpr ⟨l,(List.mem_filter.mp ml).1,hit⟩
  have keep (i) (off : i ∉ siteRows x) : t.heap.lookup i = q.heap.lookup i :=
    (log.keep _ (mt (@sub i) off)).trans (out.station.released.2.2 _ fun n =>
      off (site_subset out.edit n))
  refine ⟨pts,⟨j,path.move fun z hit => keep _ fun n =>
    (lane_safe out.edit d z hit _ n).1 rfl⟩,?_⟩
  intro z hit
  have off := lane_safe out.edit d z hit
  obtain ⟨⟨c,rc,six⟩,rec_,⟨w,rd,inc,cut⟩,lk⟩ := rows z hit
  exact ⟨⟨c,(keep _ fun n => (off _ n).2.1 rfl).trans rc,six⟩,rec_,
    ⟨w,(keep _ fun n => (off _ n).2.2.1 rfl).trans rd,inc,cut⟩,
    (keep _ fun n => (off _ n).2.2.2 w rd inc).trans lk⟩

theorem exterior (out : GuardedEdit r I J K G b flip p xs u u' f x data a lo hi zs v q s)
    (log : Effect h g (side zs (!b)) gone) (live : ∀ d, ∀ z ∈ data.archive d, ClosedSite x h z)
    (chains : Chains h (exteriorIds v x)) (decks : ∀ d, Deck h r d (data.cuts d)) :
    (∀ d, ∀ z ∈ data.archive d, ClosedSite x g z) ∧
    Chains g (fun d => (data.archive d).map SiteData.addr) ∧ ∀ d, Deck g r d (data.cuts d) := by
  obtain ⟨_,graph⟩ := PacketSite.edit_graph out.edit.edit
  obtain ⟨_,_,_,_,_,_,_,route,_⟩ := out.edit.routed.result
  refine ⟨?_,?_,?_⟩
  · intro d z mz
    apply move_closed (live _ _ mz)
    rw [out.edit.routed.archives] at mz
    exact fun i m => log.keep _ (outside graph route mz (!b) _ m)
  · simp only [out.edit.routed.archives]
    have keep (d i) (hit : i ∈ exteriorIds v x d) : g.lookup i = h.lookup i := by
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp hit
      exact log.keep _ (outside graph route mz (!b) _ (by simp [SiteData.ids]))
    exact ⟨fun d => ⟨(chains.path d).1.move (fun _ m _ lk => ⟨_,(keep d _ m).trans lk,rfl⟩),
      (chains.path d).2.move (fun _ m _ lk =>
        ⟨_,(keep d _ (List.mem_reverse.mp m)).trans lk,rfl⟩)⟩,chains.unique⟩
  intro d
  have sub : (side zs (!b)).flatMap SiteData.ids ⊆ x.both.flatMap SiteData.ids :=
    List.Subset.trans (queue_sub route) (List.filter_sublist.flatMap SiteData.ids).subset
  obtain ⟨root,nd⟩ := List.nodup_cons.mp graph.unique
  apply (decks d).move
  · intro i mi
    exact log.keep i fun n => (List.nodup_append.mp nd).2.2 _
      (List.mem_append_right _ (cut_subset out.edit.edit d mi)) _ (sub n) rfl
  obtain ⟨_,rd,field⟩ := (decks d).header
  exact ⟨_,(log.keep _ fun n => root (List.mem_append_right _ (sub n))).trans rd,field⟩

end DCH.Unified.Merger.DisjointCoreWindow.Opening
