module
public import DCH.Unified.Merger.SpineFront.JoinedPatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane Crossing
open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s t : Full}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
  (out : GuardedEdit root I J K G u u' b flip p xs h f s t owned ext x data a lo hi rows l r vs)
variable {base g k dst before rawHeap : Heap} {tab : IncidentTable} {ws : Port → Word}
  (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
  (bl : Blanked ext k (damageMask x a.pivot flip tab ws))
  (same : ∀ i, archiveOff x root i → OffIndex x tab i → dst.lookup i = k.lookup i)
  {mid : Machine}
  (post : PostSlab root I J K G u b flip p xs h f (low mid) owned before x a lo hi rows l r)
  (change : guardChange x a lo hi flip xs before ext root vs)

include out live ov post change
theorem GuardedEdit.node_off (edit : PerturbedEdit I K b p xs J G flip)
    {d : Bool} {v} (m : v ∈ data.lane d) :
    (∀ z ∈ x.all, v.node ≠ (tab z).addr) ∧
    ∀ w ∈ [lo,a.pivot,hi], w.shortcut ≠ some v.node := by
  have old (n : v.node ∈ x.all.map Loc.node) :
      (∀ z ∈ x.all, v.node ≠ (tab z).addr) ∧
      ∀ w ∈ [lo,a.pivot,hi], w.shortcut ≠ some v.node := by
    have key : v.node ∈ laneIds x := List.mem_append_right _ n
    refine ⟨fun z mz e => live.placed.fresh _ (List.mem_toFinset.mpr mz) (e ▸ lane_base live key),?_⟩
    intro w mw hit
    have mem := anchor_lane post.near (show w ∈ [lo,a.pivot,hi] by simp at mw ⊢;tauto)
    obtain ⟨c,mc,e⟩ := List.mem_map.mp (live.graph.shortcut _ (inAll mem) _ hit)
    exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_cons.mp
      live.graph.unique).2).1).2.2 _ key _
        (List.mem_flatMap.mpr ⟨_,Cut.both mc,List.mem_cons_self⟩) e.symm
  by_cases fresh : v ∈ vs
  · unfold guardChange at change
    cases flip
    · rw [ite_eq_right (by decide),(post.plan edit).side] at change
      obtain ⟨patch,g,_,_,_,step,dis,_,_,free,ready,_⟩ := change
      have off := dis _ (ready.tagged.mem fresh)
      refine ⟨fun z mz e => off (e.symm ▸ post.incident_live live ov step mz),?_⟩
      intro w mw hit
      obtain ⟨_,rd,_⟩ := post.cut_access (anchor_lane post.near mw) hit
      exact free _ (ready.tagged.mem fresh) (Finmap.mem_of_lookup_eq_some rd)
    rw [ite_eq_left rfl] at change
    obtain ⟨_,_,_,_,_,rfl,_,_⟩ := change
    obtain rfl := List.mem_singleton.mp fresh
    have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
    exact old (List.mem_map_of_mem (a:=a.pivot) mp)
  apply old;apply List.mem_map_of_mem
  by_cases e : d = b
  · subst d
    obtain ⟨_,_,span,now⟩ := out.model.span
    apply inAll (b:=b)
    simp [now] at m
    simp [span];tauto
  have ne : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  rw [ne,out.model.other] at m
  exact inAll m

include bl same
theorem GuardedEdit.reduced (edit : PerturbedEdit I K b p xs J G flip)
    (eq : ext = Passage.complete rawHeap lo a.pivot hi vs) (d : Bool) :
    Reduced (damageMask x a.pivot flip tab ws) rawHeap dst (data.lane d) := by
  intro v mv p q u w rd
  obtain ⟨idx,off⟩ := out.node_off live ov post change edit mv
  have keep := (out.locations edit mv).2.2
  have old : ext.lookup v.node = rawHeap.lookup v.node := by
    rw [eq,Passage.complete,Passage.patch_ne (off _ (by simp)),repaired,retarget,
      updField_lookup_ne _ _ (fun h => off lo (by simp) (guardTarget_eq_some.mp h).2),
      updField_lookup_ne _ _ (fun h => off hi (by simp) (guardTarget_eq_some.mp h).2)]
  apply reduced_node bl (old.trans rd) (same _ keep idx)
  intro j hit
  obtain ⟨_,mz,⟨_,ok⟩|⟨e,_⟩⟩ := reaches live.graph hit
  · exact ok
  exact (idx _ mz e).elim

end DCH.Unified.Merger.SpineFront
