module
public import DCH.Unified.Merger.SpineFront.BlankSweep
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

variable {base g k dst : Heap} {tab : IncidentTable} {ws : Port → Word}
  (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
  (bl : Blanked ext k (effects x a.pivot flip tab ws (Crossing.jobs Crossing.slots)))

include out live ov
theorem GuardedEdit.cache_off (edit : PerturbedEdit I K b p xs J G flip)
    {v : Loc} {d} (m : v ∈ data.lane d) (j) : ¬ Writes x tab v.cache j := by
  intro hit
  have old (n : v.cache ∈ x.all.map Loc.cache) := (writes_off live hit).2.2.1 n
  by_cases fresh : v ∈ vs
  · obtain ⟨_,_,post,change⟩ := out.slab
    unfold guardChange at change
    cases flip
    · rw [ite_eq_right (by decide),(post.plan edit).side] at change
      obtain ⟨patch,_,_,_,_,step,dis,_,_,_,ready,_⟩ := change
      obtain ⟨_,lk,_⟩ := (ready.assets _ fresh).1
      apply dis _ (Finmap.mem_of_lookup_eq_some lk)
      obtain ⟨w,mw,⟨e,_⟩|⟨e,_⟩⟩ := hit
      · rw [e];exact post.lane_live live ov step (node_key mw)
      rw [e];exact post.incident_live live ov step mw
    rw [ite_eq_left rfl] at change
    obtain ⟨_,_,_,_,_,rfl,_,_⟩ := change
    obtain rfl := List.mem_singleton.mp fresh
    have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
    exact old (List.mem_map_of_mem (a:=a.pivot) (f:=Loc.cache) mp)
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

def OffIndex (x : Data) (tab : IncidentTable) (i : ℕ) := ∀ v ∈ x.all, i ≠ (tab v).addr

include bl
theorem GuardedEdit.disconnect_pins (edit : PerturbedEdit I K b p xs J G flip)
    (same : ∀ i, archiveOff x root i → OffIndex x tab i → dst.lookup i = k.lookup i) :
    SurvivingCutPins data dst ∧ ∀ q ∈ I.visible, q ≠ p → u' q = u q ∧ u' q ∈ dst := by
  have carry {i} (off : archiveOff x root i) (no : ∀ j, ¬ Writes x tab i j) :
      dst.lookup i = ext.lookup i := (same _ off (fun v m eq => no 0 ⟨_,m,.inr ⟨eq,by decide⟩⟩)).trans
    (bl.same fun _ hit => no _ (reaches live.graph hit))
  obtain ⟨_,_,post,_⟩ := out.slab
  constructor
  · intro d c m
    obtain ⟨z,mz,addr,left,right⟩ := out.model.cuts d c m
    have cut (i) (n : i ∈ z.ids) : dst.lookup i = ext.lookup i := by
      have key : i ∈ cutKeys x := List.mem_flatMap.mpr ⟨_,Cut.both (retained_mem.mp mz).1,n⟩
      exact carry (archiveOff.old live.graph (List.mem_append_right _ key))
        (fun _ hit => (writes_off live hit).2.1 key)
    have cache (v) (mv : v ∈ data.lane d) := carry (out.locations edit mv).1
      (out.cache_off live ov edit mv)
    obtain ⟨⟨l,r⟩,u,v,br,⟨_,_,lu,lv,a,b⟩,_,rd,fields⟩ := out.pins d c m
    exact ⟨⟨(cut _ (by rw [left];simp [Cut.ids])).trans l,
      (cut _ (by rw [right];simp [Cut.ids])).trans r⟩,_,_,br,⟨_,_,
      (cache _ br.left).trans lu,(cache _ br.right).trans lv,a,b⟩,_,
      (cut _ (by rw [addr];simp [Cut.ids])).trans rd,fields⟩
  intro q mq ne
  obtain ⟨eq,mem⟩ := out.names.survivor q mq ne
  obtain ⟨v,mv,_,addr⟩ := post.logical.names _ mq
  have off := archiveOff.old live.graph (List.mem_append_left _ (loc_key (inAll mv)))
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp mem
  rw [eq,←addr] at rd ⊢
  exact ⟨rfl,Finmap.mem_of_lookup_eq_some ((carry off (fun _ hit =>
    (writes_off live hit).2.2.2 (List.mem_map_of_mem (inAll mv)))).trans rd)⟩

end DCH.Unified.Merger.SpineFront
