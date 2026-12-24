module

public import DCH.Merger.BuildBypasses
import Mathlib.Tactic

/-! # The side from which an event search approaches an old bypass

At a real event the facing source is adjacent to its event column on
its input chain. Thus excluding the event from an open protected arc
also excludes its starting candidate. For a virtual gap the starting
candidate and the event side are fixed by the extreme input.
-/

@[expose] public section
namespace DCH.Merger
open Set

namespace BridgeEvent

/-- Associate an actual real event column, or either facing source
itself at a gap. No strict vertex lies between the event column and
the starting candidate on either searched side. -/
theorem strict_columns {S T : Finset Point} {l r a b : Point}
    (ev : BridgeEvent S T l r a b) :
    ∃ x y : ℝ, a.1 ≤ x ∧ y ≤ b.1 ∧
      (∀ p ∈ upperVertices S, a.1 < p.1 → x < p.1) ∧
      (∀ p ∈ upperVertices T, p.1 < b.1 → p.1 < y) ∧
      ((∃ q ∈ upperHull S ∩ upperHull T, x=q.1 ∧ y=q.1) ∨ (x=a.1 ∧ y=b.1 ∧ (∀ p∈S,p.1≤a.1) ∧ ∀ p∈T,b.1≤p.1)) := by
  have finite {U : Finset Point} {c d q : Point} (cd : Adjacent (upperVertices U) c d)
      (inside : q.1 ∈ Ioo c.1 d.1) (height : q.2 = edgeHeight c d q.1) : q ∈ upperHull U := by
    have ce := (mem_upperClosure_over_edge cd ⟨inside.1.le,inside.2.le⟩).mpr height.le
    have top := (Overlay.closure_iff_roof.mp ce).1
    have roofMem : (q.1,Overlay.roof (UpperChain U) q.1) ∈ upperClosure U :=
      Overlay.closure_iff_roof.mpr ⟨top,le_rfl⟩
    exact (Overlay.upperHull_iff_graph_or_ray _).mpr (.inl ((Overlay.graph_roof (upperChain_increasing U) _).mpr
      ⟨top,(Overlay.closure_iff_roof.mp ce).2.antisymm ((upperEdge_support cd _ roofMem).trans_eq height.symm)⟩))
  have side {U : Finset Point} {q c : Point} (cv : c ∈ upperVertices U)
      (eq : q.1=c.1) (low : q.2 < c.2) (extreme : (∀ p ∈ U, c.1 ≤ p.1) ∨ (∀ p ∈ U, p.1 ≤ c.1)) :
      q ∈ upperHull U := by
    have qc : q ∈ upperClosure U := ⟨c.2,low.le,eq ▸ subset_convexHull ℝ _ (upperVertices_subset _ cv)⟩
    obtain ⟨span,roof⟩ := Overlay.closure_iff_roof.mp qc
    refine (Overlay.upperHull_iff_graph_or_ray _).mpr (.inr ⟨span,?_,roof⟩)
    rintro ⟨⟨p,hp,pr⟩,w,hw,rw'⟩
    rcases extreme with first | last
    · exact pr.not_ge (eq ▸ first p (upperVertices_subset _ (mem_upperChain.mp hp)))
    · exact rw'.not_ge (eq ▸ last w (upperVertices_subset _ (mem_upperChain.mp hw)))
  cases ev with
  | transverse u v e au vb xa xb ya yb _ _ =>
    refine ⟨e.1,e.1,xa.1.le,xb.2.le,fun p pv lt => xa.2.trans_le (au.2.2.2 p pv lt),?_,
      .inl ⟨e,⟨finite au xa ya,finite vb xb yb⟩,rfl,rfl⟩⟩
    intro p pv lt
    have pv' : p.1 ≤ v.1 := le_of_not_gt (fun past => lt.not_ge (vb.2.2.2 p pv past))
    exact pv'.trans_lt xb.1
  | leftRay u au inside bv above first _ =>
    let q : Point := (b.1,edgeHeight a u b.1)
    have low : q.2 < b.2 := lt_of_not_ge (fun h => above ((mem_upperClosure_over_edge (p := b) au
      ⟨inside.1.le,inside.2.le⟩).mpr h))
    exact ⟨b.1,b.1,inside.1.le,le_rfl,fun p pv lt => inside.2.trans_le (au.2.2.2 p pv lt),fun _ _ lt => lt,
      .inl ⟨q,⟨finite au inside rfl,side bv rfl low (.inl first)⟩,rfl,rfl⟩⟩
  | rightRay v vb inside av above last _ =>
    let q : Point := (a.1,edgeHeight v b a.1)
    have low : q.2 < a.2 := lt_of_not_ge (fun h => above ((mem_upperClosure_over_edge (p := a) vb
      ⟨inside.1.le,inside.2.le⟩).mpr h))
    refine ⟨a.1,a.1,le_rfl,inside.2.le,fun _ _ lt => lt,?_,
      .inl ⟨q,⟨side av rfl low (.inr last),finite vb inside rfl⟩,rfl,rfl⟩⟩
    intro p pv lt
    exact (le_of_not_gt (fun past => lt.not_ge (vb.2.2.2 p pv past))).trans_lt inside.1
  | gap _ _ _ last first => exact ⟨a.1,b.1,le_rfl,le_rfl,fun _ _ h => h,fun _ _ h => h,.inr ⟨rfl,rfl,last,first⟩⟩

theorem source_columns {S T : Finset Point} {l r a b : Point}
    (ev : BridgeEvent S T l r a b) :
    ∃ x y : ℝ, a.1 ≤ x ∧ y ≤ b.1 ∧
      (∀ p ∈ upperVertices S, a.1 < p.1 → x ≤ p.1) ∧
      (∀ p ∈ upperVertices T, p.1 < b.1 → p.1 ≤ y) ∧
      ((∃ q ∈ upperHull S ∩ upperHull T, x=q.1 ∧ y=q.1) ∨ (x=a.1 ∧ y=b.1)) := by
  obtain ⟨x,y,ax,yb,nearL,nearR,real|gap⟩ := ev.strict_columns
  · exact ⟨x,y,ax,yb,fun p hp h => (nearL p hp h).le,fun p hp h => (nearR p hp h).le,.inl real⟩
  · exact ⟨x,y,ax,yb,fun p hp h => (nearL p hp h).le,fun p hp h => (nearR p hp h).le,.inr ⟨gap.1,gap.2.1⟩⟩

/-- The two actual facing cells cannot lie inside a protected open
arc whose boundary equalities are excluded. End-ray coincidences and
the virtual separator gap require no additional position premise. -/
theorem starts_avoid {S T : Finset Point} {l r a b : Point} (ev : BridgeEvent S T l r a b) :
    (∀ u v : Point,v∈upperVertices S → (∀ q∈upperHull S ∩ upperHull T,q.1∉Ioo u.1 v.1) → a.1∉Ioo u.1 v.1) ∧
    (∀ u v : Point,u∈upperVertices T → (∀ q∈upperHull S ∩ upperHull T,q.1∉Ioo u.1 v.1) → b.1∉Ioo u.1 v.1) := by
  obtain ⟨x,y,ax,yb,left,right,real|gap⟩ := ev.strict_columns
  · obtain ⟨q,both,rfl,rfl⟩ := real
    exact ⟨fun _ _ vv out within => out q both ⟨within.1.trans_le ax,left _ vv within.2⟩,
      fun _ _ uv out within => out q both ⟨right _ uv within.1,yb.trans_lt within.2⟩⟩
  · obtain ⟨_,_,last,first⟩ := gap
    exact ⟨fun _ _ vv _ inside => inside.2.not_ge (last _ (upperVertices_subset _ vv)),
      fun _ _ uv _ inside => inside.1.not_ge (first _ (upperVertices_subset _ uv))⟩

/-- The event itself lies outside the protected arc. The gap between
its facing input and its column contains no other input columns. If
the facing input were strictly inside the arc, the nearer arc endpoint
would lie in that gap, unless it coincided with the event column. -/
theorem left_start_avoids {a u v : Point} {x : ℝ} {S : Finset Point}
    (ax : a.1 ≤ x)
    (near : ∀ q ∈ upperVertices S, a.1 < q.1 → x ≤ q.1)
    (vv : v ∈ upperVertices S) (outside : x ∉ Ioo u.1 v.1) (distinct : x ≠ v.1) :
    a.1 ∉ Ioo u.1 v.1 := by
  intro inside
  have xv := near v vv inside.2
  exact outside ⟨inside.1.trans_le ax,lt_of_le_of_ne xv distinct⟩

theorem right_start_avoids {b u v : Point} {y : ℝ} {S : Finset Point}
    (yb : y ≤ b.1) (near : ∀ q ∈ upperVertices S, q.1 < b.1 → q.1 ≤ y)
    (uv : u ∈ upperVertices S) (outside : y ∉ Ioo u.1 v.1) (distinct : y ≠ u.1) :
    b.1 ∉ Ioo u.1 v.1 := by
  intro inside
  have uy := near u uv inside.1
  exact outside ⟨lt_of_le_of_ne uy distinct.symm,yb.trans_lt inside.2⟩

end BridgeEvent
end DCH.Merger
