module
public import DCH.Unified.Merger.SpineFront.IndexResult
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
  (post : PostSlab root I J K G u b false p xs h f (low s) owned ext x a lo hi rows l r)

variable {dst : Heap} {vs : List Loc}
  (change : guardChange x a lo hi false xs ext dst root vs)
variable {base g : Heap} {tab : IncidentTable} (live : ViewGraph x root base g tab)
  (ov : SpineOverlay x g h) {v : Loc}
open Crossing Sweep
variable {k : Heap} {ws : Port → Word}
  (log : StageLog x root lo a.pivot hi false tab ws dst k (ids rows))

theorem StageLog.read {fl : Bool} {ys} (log : StageLog x root lo a.pivot hi fl tab ws dst k ys)
    (graph : Graph x root base) {i} (off : archiveOff x root i) (no : ∀ j, ¬Writes x tab i j) :
    k.lookup i = dst.lookup i := by
  obtain ⟨_,_,_,_,bl,wash,ret,_⟩ := log.events
  exact (ret.same _ off.1 off.2).trans ((wash.same _ (fun _ m eq =>
    no 0 ⟨_,m,.inr ⟨eq,by decide⟩⟩)).trans (bl.same fun _ hit => no _ (reaches graph hit)))

include post change live ov log
theorem PostSlab.new_live (edit : PerturbedEdit I K b p xs J G false)
    (sep : owned.Disjoint dst) (m : v ∈ vs) : Live k v := by
  rw [guardChange,ite_eq_right (by decide),(post.plan edit).side] at change
  obtain ⟨patch,g',idx,e,_,step,dis,cells,eq,free,ready,ends⟩ := change
  have safe (i) (mi : i ∈ patch) : archiveOff x root i := by
      have final : i ∈ dst := by
        rw [eq,←Finmap.mem_keys,Passage.complete_keys,spliced,linked_keys,Finmap.mem_keys]
        exact Finmap.mem_union.mpr (.inl mi)
      have no : i ∉ owned := fun hit => sep _ hit final
      have miss (n : i = root ∨ i ∈ x.both.flatMap SiteData.ids) : False := by
        have old : i ∈ base := by
          rw [←Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
          exact List.mem_cons.mpr (n.imp_right (List.mem_append_right _))
        have mb : i ∈ ext := by
          apply Or.resolve_left _ no
          rw [←Finmap.mem_union,←Finmap.mem_keys,post.domain,ov.keys,Finmap.mem_keys]
          exact live.placed.old old
        obtain ⟨_,lk⟩ := Finmap.mem_iff.mp mb
        have off : i ∉ cutKeys x := by
          intro key
          have bad := archiveOff.old live.graph (List.mem_append_right _ key)
          exact n.elim bad.1 bad.2
        obtain ⟨_,rd,_⟩ := step.carry off lk
        exact dis _ mi (Finmap.mem_of_lookup_eq_some rd)
      exact ⟨fun n => miss (.inl n),fun n => miss (.inr n)⟩
  have carry {i} (mi : i ∈ patch) : k.lookup i = dst.lookup i := by
    apply log.read live.graph (safe _ mi)
    rintro _ ⟨u,mu,⟨rfl,_⟩|⟨rfl,_⟩⟩
    · exact dis _ mi (post.lane_live live ov step (node_key mu))
    exact dis _ mi (post.incident_live live ov step mu)
  obtain ⟨⟨_,cache,ptr⟩,u,⟨⟨_,lk,inc,cut⟩,record⟩,apart⟩ := ready.assets _ m
  have join := post.join step cells dis ready ends
  have mem := Finmap.mem_of_lookup_eq_some record
  have off {w} (mw : w ∈ [lo,a.pivot,hi]) : guardTarget a.pivot w ≠ some u.addr :=
    fun hit => dis _ mem (post.guard_target_live step mw hit)
  have keep : dst.lookup u.addr = some (incidentRow u) := by
    have no : a.pivot.shortcut ≠ some u.addr := by
      intro hit
      obtain ⟨_,rd,_⟩ := post.cut_access (anchor_lane post.near (by simp)) hit
      exact free _ mem (Finmap.mem_of_lookup_eq_some rd)
    rw [eq,Passage.complete,Passage.patch_ne no,repaired,retarget,updField_lookup_ne _ _ (off (w:=lo) (by simp)),
      updField_lookup_ne _ _ (off (w:=hi) (by simp)),spliced,
      (caps ends).away (join.new_away mem join.left) (join.new_away mem join.right) apart]
    exact TieBookWrapper.leftRead record
  have stable : StableFields (patch ∪ stripped a idx g') dst := by
    rw [eq,spliced];exact stable_link.trans (repair_stable _ _ _ _ _)
  obtain ⟨_,lk',key,_⟩ := stable _ _ (TieBookWrapper.leftRead cache)
  obtain ⟨_,rd,six,seven⟩ := stable _ _ (TieBookWrapper.leftRead lk)
  exact ⟨⟨_,(carry (Finmap.mem_of_lookup_eq_some cache)).trans lk',key.trans ptr⟩,u,
    ⟨_,(carry (Finmap.mem_of_lookup_eq_some lk)).trans rd,six.trans inc,seven.trans cut⟩,
    (carry mem).trans keep⟩

end DCH.Unified.Merger.SpineFront
