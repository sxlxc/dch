module
public import DCH.Unified.Merger.DisjointCoreWindow.DamageReadback
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

variable {x : Data} {r : ℕ} {h : Heap} {d east : Bool} {J : Inputs} {t : Params}
  {v : Loc} {c : Cut} {k : Shortcut}

theorem wing_contact (graph : Graph x r h) (dir : Direction t J x d) (legal : J.Legal) (chords : Chords x d)
    (mv : v ∈ x.lane d) (hit : c ∈ wingCut x east v) (ev : c.symbolic.evalOption t = some k) :
    (v.eval t).1 ∈ k.extent (upperClosure (J.side d).toFinset) := by
  have mc := wing_mem graph mv east hit
  obtain ⟨a,b,l,r⟩ := cut_vertices graph dir legal chords mc ev
  rw [k.extent_of_vertices l r,a,b]
  unfold wingCut at hit
  cases e : linkedCut x v with
  | some z =>
    rw [e] at hit
    obtain rfl : z = c := Option.some.inj hit
    have inside := (linked_interval graph dir legal chords mc mv).mp e
    exact ⟨inside.1.le,inside.2.le⟩
  | none =>
    rw [e] at hit
    have eq := of_decide_eq_true
      (Option.filter_eq_some_iff.mp (show boundaryCut x east v = some c from hit)).2
    rw [show v.eval t = (tip east c).eval t by simp only [Loc.eval,eq]]
    have le := (dir.valid c mc).le
    cases east
    · exact ⟨le,le_rfl⟩
    exact ⟨le_rfl,le⟩

theorem direct_subset (graph : Graph x r h) (dir : Direction t J x d) (legal : J.Legal) (chords : Chords x d)
    {lo p hi : Loc} (lane : [lo,p,hi] ⊆ x.lane d) {view : SpliceView}
    (left : view.leftEnd = some (lo.eval t)) (old : view.old = p.eval t)
    (right : view.rightEnd = some (hi.eval t)) :
    directCuts x lo p hi ⊆ cutsNear x t J d view := by
  intro c mc
  have one {v : Loc} (mv : v ∈ [lo,p,hi]) (east : Bool) (hit : c ∈ wingCut x east v) :
      c ∈ cutsNear x t J d view := by
    have cut := wing_mem graph (lane mv) east hit
    obtain ⟨k,ev,mk⟩ := cut_eval dir cut
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr cut,k,Finset.mem_filter.mpr
      ⟨mk,_,?_,wing_contact graph dir legal chords (lane mv) hit ev⟩,ev⟩
    simp [SpliceView.anchors,left,old,right]
    simp at mv
    rcases mv with rfl|rfl|rfl <;> simp
  simp only [directCuts,Finset.mem_union,Option.mem_toFinset] at mc
  rcases mc with (m|m)|m
  · exact one (by simp) false m
  · exact one (by simp) false (wing_strict false m)
  exact one (by simp) true m

end DCH.Unified.Merger.DisjointCoreWindow
