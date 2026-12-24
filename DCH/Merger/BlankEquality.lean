module

public import DCH.Merger.BlankForward
import Mathlib.Tactic

/-! No equality or reverse band enters the closed edited interval. At every one of its columns the raw hull is strictly higher than the covering shortcut. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex Historical
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace SourceFace.Blank
variable {l r : Point} {v : SpliceView} {x : ℝ} {V : Finset Point} {old : List CutGuard}
  {p q z : SiteEnd S V H} {tab : CandidateTable S}
variable (edit : Blank v V T H old l r)
local notation "Prior" => SiteEnd S V H
local notation "Next" => SiteEnd S T H

include edit in
theorem strict {g : CutGuard} (m : g∈old) (lo : g.lo<l.1) (hi : r.1<g.hi)
    (pos : x∈Icc l.1 r.1) : g.cut.height x<edgeHeight l r x := by
  obtain ⟨a,b⟩ := edit.high m lo hi
  rw [g.cut.height_as_affine] at a b ⊢
  let δ := min (l.2-(g.cut.height l.1)) (r.2-(g.cut.height r.1))
  have da : δ≤l.2-(g.cut.height l.1) := min_le_left ..
  have db : δ≤r.2-(g.cut.height r.1) := min_le_right ..
  rw [g.cut.height_as_affine] at da db
  have h : 0<δ := by unfold δ;rw [g.cut.height_as_affine,g.cut.height_as_affine]; exact lt_min (sub_pos.mpr a) (sub_pos.mpr b)
  have lift := edgeHeight_ge_in_slab (edit.bounds.1.trans edit.bounds.2)
    (m:=edgeSlope g.cut.left g.cut.right) (k:=g.cut.left.2-edgeSlope g.cut.left g.cut.right*g.cut.left.1+δ) (by linarith) (by linarith) pos
  linarith

include edit in
theorem no_equal (cuts : ∀k∈H,k.Local (upperClosure S) (upperClosure V))
    (e : EdgeEquality S V H) : e.point.1∉Icc l.1 r.1 := by
  intro pos
  obtain ⟨g,m,lo,hi⟩ := edit.owner
  have inner : InnerSpan (UpperChain V) e.point.1 :=
    inner_between (SourceFace.tip edit.index m (.inl rfl)).1.1
      (SourceFace.tip edit.index m (.inr rfl)).1.1 ⟨lo.trans_le pos.1,pos.2.trans_lt hi⟩
  have on := (front_unchanged cuts e.inner).mp e.facing
  have graph := ((upperHull_iff_graph_or_ray e.point).mp on).resolve_right (fun ray => ray.2.1 inner)
  have height := ((graph_roof (upperChain_increasing V) e.point).mp graph).2
  have chord := (convex_upperClosure V).segment_subset
    (edit.valid.anchor_present (.inl edit.left)).1.1
    (edit.valid.anchor_present (.inr edit.right)).1.1 (chord_graph (edit.bounds.1.trans edit.bounds.2) pos)
  have closed : IsClosed (clippedRegion (upperClosure V) H) := by
    rw [←discretize_exact]
    exact isClosed_upperClosure _
  have below := (mem_clippedRegion.mp
    (show e.point∈clippedRegion (upperClosure V) H from
      closed.closure_eq ▸ e.facing.1)).2
    g.cut ((edit.index.members _).mpr ⟨g,m,rfl⟩)
  exact (edit.strict m lo hi pos).not_ge ((closure_iff_roof.mp chord).2.trans (height.symm.le.trans below))

end SourceFace.Blank

end DCH.Merger
