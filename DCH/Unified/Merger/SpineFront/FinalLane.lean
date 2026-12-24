module
public import DCH.Unified.Merger.SpineFront.FinalFresh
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

include post change live ov log
theorem PostSlab.uncut (edit : PerturbedEdit I K b p xs J G flip) (mv : v ∈ x.all)
    (ok : active a.pivot flip v) : ViewLive k (revised x a lo hi v) (MaskedAt x h (revised x a lo hi v)) := by
  obtain ⟨_,lk,ptr⟩ := post.current_cache change live ov edit mv ok
  obtain ⟨_,rd,key,cut⟩ := (post.current_index change live ov edit mv ok).loc
  obtain ⟨u,eq,rec_⟩ := (post.index_result change live ov log edit mv ok).1
  have loc : (revised x a lo hi v).addr = v.addr ∧ (revised x a lo hi v).cache = v.cache := by
    unfold revised;split
    next e => subst v;exact ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  rw [loc.1] at rd
  refine ⟨⟨_,?_,ptr.trans (congrArg Word.ptr loc.1.symm)⟩,u,⟨_,?_,by rw [eq,key],cut⟩,rec_⟩
  · rw [loc.2,log.read live.graph (archiveOff.old live.graph (List.mem_append_left _ (cache_key mv)))
      (fun j hit => (writes_off live hit).2.2.1 (List.mem_map_of_mem mv)),lk]
  rw [loc.1,log.read live.graph (archiveOff.old live.graph (List.mem_append_left _ (loc_key mv)))
      (fun j hit => (writes_off live hit).2.2.2 (List.mem_map_of_mem mv)),rd]

theorem PostSlab.final_lane (edit : PerturbedEdit I K b p xs J G flip)
    (sep : owned.Disjoint dst) {data : Data} (model : Forecast x data I J K G b flip a lo hi xs vs)
    (d : Bool) (mv : v ∈ data.lane d) : ViewLive k v (MaskedAt x h v) := by
  obtain ⟨pre,tail,span,now⟩ := model.span
  have mp : a.pivot ∈ x.lane b := by simp [span]
  have old (n : v ∈ remaining x a.pivot) : ViewLive k v (MaskedAt x h v) := by
    obtain ⟨m,ne⟩ := mem_remaining.mp n
    simpa [revised,ne] using post.uncut change live ov log edit m (.inr ne)
  by_cases e : d = b
  · subst d
    by_cases fresh : v ∈ vs
    · cases flip
      · exact .of (post.new_live change live ov log edit sep fresh)
      have ch := change
      rw [guardChange,ite_eq_left rfl] at ch
      obtain ⟨_,_,_,_,_,rfl,_,_⟩ := ch
      obtain rfl := List.mem_singleton.mp fresh
      simpa [revised] using post.uncut change live ov log edit (inAll mp) (.inl rfl)
    apply old
    apply outside_span live.graph span
    simp [now] at mv; simp;tauto
  have other : d = !b := by cases b <;> cases d <;> first | rfl | contradiction
  rw [other,model.other,←other] at mv
  apply old
  apply mem_remaining.mpr
  refine ⟨inAll mv,?_⟩
  rintro rfl
  exact e ((lane_side live.graph mv).symm.trans (lane_side live.graph mp))

theorem PostSlab.outer_cache (edit : PerturbedEdit I K b p xs J G flip)
    (mv : v ∈ x.all) (ne : v ≠ a.pivot) : k.lookup v.cache = h.lookup v.cache := by
  rw [log.read live.graph (archiveOff.old live.graph (List.mem_append_left _ (cache_key mv)))
    (fun j hit => (writes_off live hit).2.2.1 (List.mem_map_of_mem mv))]
  exact post.original_cache change live ov edit mv ne

end DCH.Unified.Merger.SpineFront
