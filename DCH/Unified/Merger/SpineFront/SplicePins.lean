module
public import DCH.Unified.Merger.SpineFront.KeepPins
public import DCH.Unified.Merger.SpineFront.PassagePins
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
  (post : PostSlab root I J K G u b false p xs h f s owned ext x a lo hi rows l r)

variable {y : Data} {vs us : List Loc} {d : Bool} {c z : Cut} {v w : Loc}
  (out : Forecast x y I J K G b false a lo hi xs vs)
variable {dst patch : Heap} {idx : IncidentRec} {m : Full} {e : Option Endpoints}
  (step : DroppedCut root x b (obsolete x b a lo hi false xs) ext dst)
  (cells : PivotCells a idx dst) (dis : patch.Disjoint dst)
  (ready : PacketReady x a lo hi xs patch vs m)
  (ends : Ends (mainBank (aux m)) patch (vs.map Loc.addr) (vs.map Loc.node) e)

include post step cells dis
theorem PostSlab.live_cache (mv : v ∈ x.all) (ne : v ≠ a.pivot) :
    LiveCache (patch ∪ stripped a idx dst) v := by
  obtain ⟨_,_,_,live,ov⟩ := post.input
  have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
  have eq := post.idx_addr step cells live ov
  have fresh : v.cache ≠ idx.addr := by
    rw [eq]
    exact fun e => live.placed.fresh _ (List.mem_toFinset.mpr mp)
      (e ▸ lane_base live (cache_key mv))
  have read := (post.lane_read live step (cache_key mv)).trans (post.exterior.cache v mv).symm
  have off : v.cache ∉ patch := fun hit => dis _ hit (post.lane_live live ov step (cache_key mv))
  obtain ⟨_,lk,ptr⟩ := (post.cache mv).2
  refine ⟨_,?_,ptr⟩
  rw [Finmap.lookup_union_right off,stripped,Anchors.rest,
    Finmap.lookup_erase_ne (live.graph.separate mp mv).1.symm,
    Finmap.lookup_erase_ne ((live.graph.separate mv mp).2 ne).2,
    Finmap.lookup_erase_ne (node_apart live.graph mv mp).2,Finmap.lookup_erase_ne fresh,read,lk]

include out ends ready
theorem Forecast.splice_pins (edit : PerturbedEdit I K b p xs J G false)
    (guardRows : Passage.Adjusted y (repaired ext lo a.pivot hi vs) lo a.pivot hi vs) :
    SurvivingCutPins y (Passage.complete (spliced patch a idx dst lo hi e) lo a.pivot hi vs) := by
  have pts := ready.points
  rw [(post.plan edit).side] at pts
  refine guardRows.pins ?_ ?_
  · intro d v mv
    have cache : LiveCache (patch ∪ stripped a idx dst) v := by
      obtain ⟨pre,tail,span,now⟩ := out.span
      have ne : v ≠ a.pivot := by
        rintro rfl
        by_cases same : d = b
        · subst d
          exact out.off post edit pts (List.mem_map_of_mem mv)
        have diff : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
        rw [show y.lane d = x.lane d by rw [diff,out.other]] at mv
        obtain ⟨_,_,_,live,_⟩ := post.input
        exact same ((lane_side live.graph mv).symm.trans
          (lane_side live.graph (show a.pivot ∈ x.lane b by simp [span])))
      by_cases fresh : v ∈ vs
      · obtain ⟨_,lk,ptr⟩ := (ready.assets v fresh).1
        exact ⟨_,TieBookWrapper.leftRead lk,ptr⟩
      apply post.live_cache step cells dis _ ne
      by_cases same : d = b
      · subst d
        apply inAll (b:=b)
        simp [now] at mv
        simp [span];tauto
      have diff : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
      rw [diff,out.other] at mv
      exact inAll mv
    obtain ⟨_,lk,ptr⟩ := cache
    obtain ⟨_,rd,eq,_⟩ := stable_link (a:=pins lo) (b:=pins hi) (e:=e) _ _ lk
    obtain ⟨_,fin,_,_,same,_⟩ := retarget_read rd lo a.pivot hi (westGuard lo hi vs) (eastGuard lo hi vs)
    exact ⟨_,fin,same.trans (eq.trans ptr)⟩
  intro d c mc v w row
  obtain ⟨z,mz,addr,left,right⟩ := out.cuts d c mc
  exact post.retain_pin step cells dis ready ends (retained_mem.mp mz).1 addr left right mz row

end DCH.Unified.Merger.SpineFront
