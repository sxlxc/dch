module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FreeLane
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexedCommit
public import DCH.Unified.Merger.SpineFront.PassageIsolated
import Mathlib.Tactic

/-! A replacement packet starts with empty pin ports. Retained and demoted caches carry their former pin. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace PinCourse
open SpineFront
open DisjointCoreBack.Hull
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

def Combines (x : Data) (h : Heap) (pivot : Loc) (flip : Bool) (k : Heap) (v : Loc) :=
  ∃ z ∈ x.all, z.cache = v.cache ∧ (z = v ∧ z ≠ pivot ∨ flip = true ∧ z = pivot) ∧
    ∀ row, k.lookup v.cache = some row → ∃ prev, h.lookup z.cache = some prev ∧ row 8 = prev 8

include post change live ov log in
theorem inserted (edit : PerturbedEdit I K b p xs J G flip)
    (off : archiveOff x root v.cache) (m : v ∈ vs) :
    Field k v.cache 8 .nil ∨ Combines x h a.pivot flip k v := by
  have mp := anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp)
  have side := lane_side live.graph mp
  unfold guardChange at change
  cases flip
  · rw [ite_eq_right (by decide),side] at change
    obtain ⟨patch,z,idx,e,_,step,dis,cells,rfl,df,ready,ends⟩ := change
    have join := post.join step cells dis ready ends
    have carry {i} (mi : i ∈ patch) (safe : archiveOff x root i) :
        k.lookup i = (Passage.complete (spliced patch a idx z lo hi e) lo a.pivot hi vs).lookup i := by
      apply log.read live.graph safe
      rintro _ ⟨u,mu,⟨rfl,_⟩|⟨rfl,_⟩⟩
      · exact dis _ mi (post.lane_live live ov step (node_key mu))
      exact dis _ mi (post.incident_live live ov step mu)
    obtain ⟨_,_,lk⟩ := ready.pointers.info v m
    have mc := Finmap.mem_of_lookup_eq_some lk
    left
    have no {w} (mw : w ∈ [lo,a.pivot,hi]) : guardTarget a.pivot w ≠ some v.cache :=
      fun hit => dis _ mc (post.guard_target_live step mw hit)
    unfold DisjointCoreBack.Hull.Field
    rw [carry mc off,Passage.complete,Passage.patch_ne (post.pivot_new df mc),repaired,retarget,updField_lookup_ne _ _ (no (w:=lo) (by simp)),
      updField_lookup_ne _ _ (no (w:=hi) (by simp))]
    refine ⟨cacheRow v,?_,rfl⟩
    rw [spliced,join.ends.away (join.new_away mc join.left) (join.new_away mc join.right)
      (ready.avoid m)]
    exact TieBookWrapper.leftRead lk
  rw [ite_eq_left rfl] at change
  obtain ⟨_,_,_,u',rd,rfl,drop,rfl⟩ := change
  obtain rfl := List.mem_singleton.mp m
  right
  have mall := inAll mp
  have no {z} (m : z ∈ [lo,a.pivot,hi]) : guardTarget a.pivot z ≠ some a.pivot.cache := by
    intro hit
    obtain ⟨c,mc,e⟩ := List.mem_map.mp (live.graph.shortcut _ (inAll (anchor_lane post.near m))
      _ (guardTarget_eq_some.mp hit).2)
    exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_cons.mp
      live.graph.unique).2).1).2.2 _ (cache_key mall) _
        (List.mem_flatMap.mpr ⟨_,Cut.both mc,List.mem_cons_self⟩) e.symm
  refine ⟨a.pivot,mall,rfl,.inr ⟨rfl,rfl⟩,?_⟩
  intro row lk
  change archiveOff x root a.pivot.cache at off
  change k.lookup a.pivot.cache = _ at lk
  rw [log.read live.graph off
    (fun _ hit => (writes_off live hit).2.2.1 (List.mem_map_of_mem (a:=a.pivot) mall)),
    Passage.complete,Passage.patch_ne (post.pivot_old (cache_key mall)),repaired,retarget,updField_lookup_ne _ _ (no (z:=lo) (by simp)),
    updField_lookup_ne _ _ (no (z:=hi) (by simp))] at lk
  change u'.lookup a.pivot.cache = _ at lk
  rw [drop.lane_lookup live.graph (cache_key (inAll mp)),lowered,flipHeap,
    Finmap.lookup_insert_of_ne _ rd.distinct.2.2.symm,
    Finmap.lookup_insert_of_ne _ rd.distinct.1,Finmap.lookup_insert] at lk
  cases Option.some.inj lk
  exact ⟨_,(post.exterior.cache _ mall).symm.trans rd.cacheRead,rfl⟩

variable {u' : Name} {t y : FrontMem}

theorem exterior
    (out : Edited root I J K G u u' b flip p xs h f t y owned ext x data a lo hi rows l r vs)
    (edit : PerturbedEdit I K b p xs J G flip) {d : Bool} (mv : v ∈ data.lane d) :
    Field ext v.cache 8 .nil ∨ Combines x h a.pivot flip ext v := by
  obtain ⟨_,_,_,_,_,_,live,ov,guard,_,log⟩ := out.audit
  obtain ⟨_,_,post,change⟩ := guard.slab
  by_cases m : v ∈ vs
  · exact inserted post change live ov log edit (guard.locations edit mv).1 m
  right
  obtain ⟨pre,tail,span,now⟩ := guard.model.span
  have old (m : v ∈ x.all) (ne : v ≠ a.pivot) : Combines x h a.pivot flip ext v := by
    exact ⟨v,m,rfl,.inl ⟨rfl,ne⟩,fun _ lk => ⟨_,(out.cache v m ne).symm.trans lk,rfl⟩⟩
  by_cases e : d = b
  · subst d
    have rem : v ∈ (pre ++ [lo]) ++ hi :: tail := by simp [now] at mv;simp;tauto
    exact old (mem_remaining.mp (outside_span live.graph span rem)).1
      (mem_remaining.mp (outside_span live.graph span rem)).2
  have other : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  rw [other,guard.model.other,←other] at mv
  apply old (inAll mv)
  rintro rfl
  exact e ((lane_side live.graph mv).symm.trans (lane_side live.graph (b:=b) (by simp [span])))

end PinCourse
end DCH.Unified.Merger.PhysMergerFinal.Finish
