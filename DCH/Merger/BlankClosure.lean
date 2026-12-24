module

public import DCH.Merger.SourceFaceBlank
public import DCH.Merger.SpliceExtremeLocality
import Mathlib.Tactic

/-! Apply Shortcuts with F true. The two untouched anchors are strictly above a common shortcut. Their chord keeps the clipped region unchanged throughout the replacement. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay SpliceView ApplyShortcuts CreateShortcuts
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

namespace SourceFace
variable {l r p q : Point} {v : SpliceView} {x : ℝ} {V : Finset Point} {old : List CutGuard}
  {g : CutGuard} {k : Shortcut}

structure Blank (v : SpliceView) (V T : Finset Point) (H : Finset Shortcut)
    (old : List CutGuard) (l r : Point) : Prop where
  valid : v.Valid V T
  left : v.leftEnd=some l
  right : v.rightEnd=some r
  shrinking : upperClosure T ⊆ upperClosure V
  index : Extents V H old
  blank : ¬Covered V H l.1 r.1

namespace Blank
variable (edit : Blank v V T H old l r)
include edit

theorem bounds : l.1<v.old.1 ∧ v.old.1<r.1 :=
  ⟨(edit.valid.old_left_link edit.left).2.2.1,(edit.valid.old_right_link edit.right).2.2.1⟩

theorem owner : ∃g∈old,g.lo<l.1 ∧ r.1<g.hi :=
  (blank_iff edit.index edit.valid.old_vertex ⟨edit.bounds.1.le,edit.bounds.2.le⟩).mp edit.blank

theorem high (m : g∈old) (lo : g.lo<l.1) (hi : r.1<g.hi) :
    g.cut.height l.1<l.2 ∧ g.cut.height r.1<r.2 := by
  have lt := edit.bounds.1.trans edit.bounds.2
  exact ⟨inside_cut edit.index m (edit.valid.anchor_present (.inl edit.left)).1 ⟨lo,lt.trans hi⟩,
    inside_cut edit.index m (edit.valid.anchor_present (.inr edit.right)).1 ⟨lo.trans lt,hi⟩⟩

theorem outside (off : x∉Icc l.1 r.1) : v.Outside x := by
  rcases lt_or_ge x l.1 with h|h
  · exact .inl ⟨l,edit.left,h⟩
  exact .inr ⟨r,edit.right,lt_of_not_ge (fun le => off ⟨h,le⟩)⟩

theorem clipped : clippedRegion (upperClosure T) H=clippedRegion (upperClosure V) H := by
  ext p
  rw [mem_clippedRegion,mem_clippedRegion]
  refine ⟨fun h => ⟨edit.shrinking h.1,h.2⟩,fun h => ⟨?_,h.2⟩⟩
  by_cases col : p.1∈Icc l.1 r.1
  · obtain ⟨g,m,lo,hi⟩ := edit.owner
    obtain ⟨a,b⟩ := edit.high m lo hi
    have le := h.2 g.cut ((edit.index.members _).mpr ⟨g,m,rfl⟩)
    have lt := edit.bounds.1.trans edit.bounds.2
    have chord := (convex_upperClosure T).segment_subset
      (edit.valid.anchor_present (.inl edit.left)).2.1
      (edit.valid.anchor_present (.inr edit.right)).2.1 (chord_graph lt col)
    rw [g.cut.height_as_affine] at a b le
    obtain ⟨w,hgt,at_⟩ := chord
    exact ⟨w,le.trans ((edgeHeight_ge_in_slab lt a.le b.le col).trans hgt),at_⟩
  exact (edit.valid.outside_closure (edit.outside col)).mp h.1

theorem extents : Extents T H old := by
  refine ⟨edit.index.order,edit.index.members,?_⟩
  intro g m
  have k := (edit.index.members _).mpr ⟨g,m,rfl⟩
  rw [←edit.index.geometry _ m]
  refine Subset.antisymm (fun _ h => edit.shrinking h) ?_
  rw [←Shortcut.extent_survives k edit.index.separate,←edit.clipped]
  exact fun _ h => h.1

end Blank

end SourceFace

end DCH.Merger
