module
public import DCH.Unified.Merger.DisjointCoreWindow.SurvivingFamily
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

variable {x y : Data} {r : ℕ} {h : Heap} {τ : Params} {b : Bool} {A B : Inputs}
  {a : Anchors} {lo hi : Loc} {view : SpliceView} {c : Cut} {k : Shortcut}
  {S U : Finset Point}

theorem removed_absent (ok : view.Valid S U) : view.old ∉ U := by
  let l := view.prefixPart ++ view.leftEnd.toList
  let r := view.rightEnd.toList ++ view.suffixPart
  have old : view.oldList = l ++ view.old :: r := by simp [SpliceView.oldList,l,r]
  have curr : view.newList = l ++ view.fresh ++ r := by simp [SpliceView.newList,l,r]
  have inc := ok.before.increasing
  rw [old] at inc
  obtain ⟨_,back,front⟩ := List.pairwise_append.mp inc
  intro hit
  have m := (ok.after.inputs _).mpr hit
  rw [curr,List.mem_append,List.mem_append] at m
  rcases m with (left|mid)|right
  · exact (front _ left _ List.mem_cons_self).false
  · exact ok.freshInputs _ mid (upperVertices_subset _ ok.old_vertex)
  exact ((List.pairwise_cons.mp back).1 _ right).false

/-- A cut defined using the removed point still has a strict witness on
the new lane. The guard on its inner side supplies that witness. -/
theorem TestCase.endpoint_effective
    (tst : TestCase x b a lo hi τ A U view) (graph : Graph x r h) (legal : A.Legal) (chords : Chords x b)
    (mc : c ∈ x.cuts b) (ev : c.symbolic.evalOption τ = some k)
    (tip : c.left.point = a.pivot.point ∨ c.right.point = a.pivot.point) :
    k.effective U ∧ (k.left ∉ U ∨ k.right ∉ U) := by
  have dir := tst.direction
  obtain ⟨l,r,_,_⟩ := cut_vertices graph dir legal chords mc ev
  have absent := removed_absent tst.valid
  rw [tst.old] at absent
  rcases tip with west|east
  · have m := tst.lane (by simp : hi ∈ [lo,a.pivot,hi])
    have edge := tst.valid.old_right_link tst.right
    rw [tst.old,Loc.eval,← west] at edge
    exact ⟨⟨_,(tst.valid.anchor_present (.inr tst.right)).2,
      (linked_strict graph dir m mc ev).mp (next_linked graph dir legal chords mc m edge)⟩,
      .inl (by rw [l,Loc.eval,west];exact absent)⟩
  have m := tst.lane (by simp : lo ∈ [lo,a.pivot,hi])
  have edge := tst.valid.old_left_link tst.left
  simp only [tst.old,Loc.eval,← east] at edge
  exact ⟨⟨_,(tst.valid.anchor_present (.inl tst.left)).2,
    (linked_strict graph dir m mc ev).mp (prev_linked graph dir legal chords mc m edge)⟩,
    .inr (by rw [r,Loc.eval,east];exact absent)⟩

/-- The fixed defining line used by ApplyShortcuts cannot in general be
represented by a pair of current lane vertices. Moving a defining point
and moving a current contact are different operations. -/
theorem TestCase.fixed_family_excludes_lane_endpoints
    (tst : TestCase x b a lo hi τ A (B.side b).toFinset view) (graph : Graph x r h)
    (legal : A.Legal) (chords : Chords x b) (mc : c ∈ x.cuts b) (tip : c.left.point = a.pivot.point ∨ c.right.point = a.pivot.point)
    (exactFamily : ∀ k, k ∈ y.family τ b ↔ k ∈ x.family τ b ∧ k.effective (B.side b).toFinset)
    (src : (y.lane b).map (Loc.eval τ) = B.side b) :
    ∃ u ∈ y.cuts b, u.left ∉ y.lane b ∨ u.right ∉ y.lane b := by
  obtain ⟨k,ev,mk⟩ := cut_eval tst.direction mc
  obtain ⟨active,missing⟩ := tst.endpoint_effective graph legal chords mc ev tip
  obtain ⟨u,mu,e⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp
    ((exactFamily k).mpr ⟨mk,active⟩))
  refine ⟨u,mu,?_⟩
  have mem (v) (m : v ∈ y.lane b) : v.eval τ ∈ (B.side b).toFinset := by
    rw [List.mem_toFinset,← src];exact List.mem_map_of_mem m
  unfold SymbolicCreate.SymShortcut.evalOption at e
  split at e
  · cases Option.some.inj e
    exact missing.imp (fun off m => off (mem _ m)) (fun off m => off (mem _ m))
  contradiction

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
