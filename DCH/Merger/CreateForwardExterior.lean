module

public import DCH.Merger.CreateForwardMarks
import Mathlib.Tactic

/-! An unmarked column in the forward zone outside the scan is strictly outside both the expanded archive patch and the geometrical edit. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex Historical
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

local notation "Endpoint" => SiteEnd S T H
local notation "Gap" => MarkerGap S T H
variable {p q r : SiteEnd S T H} {tab : CandidateTable S}

namespace Historical
variable {V : Finset Point} {K : Finset Shortcut} {oldTab : CandidateTable V}
  {i j t y : SiteEnd S V H} {l r' : Point} {v : SpliceView}
  {all_ : Sites tab t y} {part : all_.Local i j} {prior : Opposite (K:=K) oldTab all_.bands}
local notation "Old" => SiteEnd S V H

open CreateShortcuts
variable {after_ : Sites tab p q} {n : ℕ} {retained : Finset Shortcut}
local notation "a_" => Prod.fst (SiteEnd.toRight i)
local notation "b_" => Prod.fst (SiteEnd.toLeft j)
local notation "U" => discretize T H

variable {patch : ArchivePatch part after_ n}
local notation "pre_" => Prod.fst (SiteEnd.toRight (Expanded.low (ArchivePatch.old patch)))
local notation "post_" => Prod.fst (SiteEnd.toLeft (Expanded.high (ArchivePatch.old patch)))

theorem Margin.before (m : Margin t i) : t.toRight.1≤ i.toRight.1 := by
  cases m with
  | same => exact le_rfl
  | inverted _ _ width => exact width.le

theorem Margin.after (m : Margin j y) : j.toLeft.1≤y.toLeft.1 := by
  cases m with
  | same => exact le_rfl
  | inverted _ _ width => exact width.le

theorem Margin.unscanned_left (m : Margin t i) (shrink : upperClosure T⊆upperClosure V)
    {x : ℝ} (span_ : Spans (UpperChain U) x) (zone : x∈forwardZone S T H) (below : x< i.toRight.1) :
    x≤t.toRight.1 := by
  cases m with
  | same => exact below.le
  | inverted e f w neg =>
    exact le_of_not_gt (fun h => (Margin.inverted e f w neg).negative shrink span_ ⟨h,below⟩ zone)

theorem Margin.unscanned_right (m : Margin j y) (shrink : upperClosure T⊆upperClosure V)
    {x : ℝ} (span_ : Spans (UpperChain U) x) (zone : x∈forwardZone S T H) (above : j.toLeft.1<x) :
    y.toLeft.1≤x := by
  cases m with
  | same => exact above.le
  | inverted e f w neg =>
    exact le_of_not_gt (fun h => (Margin.inverted e f w neg).negative shrink span_ ⟨above,h⟩ zone)

theorem ArchivePatch.marked (patch : ArchivePatch part after_ n) :
    patch.markers⊆after_.markerSet :=
  fun _ m => patch.window.live_marks (Finset.mem_filter.mp m).1

theorem FringeInput.guarded (h : FringeInput part prior v l r' T) (bracket : patch.Brackets l r') :
    (∀z∈after_.markerSet,z.1∈Ioo a_ b_ → z∈patch.markers) ∧
    MarkedColumn after_.markerSet pre_ ∧ MarkedColumn after_.markerSet post_ := by
  obtain ⟨front,back⟩ := h.same_wings patch bracket
  refine ⟨?_,⟨_,patch.window.front_marks (front.symm ▸ patch.old.front.stop_mark),rfl⟩,
    ⟨_,patch.window.back_marks (back.symm ▸ patch.old.back.first_mark),rfl⟩⟩
  intro z mz pos
  rw [patch.window.markers,front,back] at mz
  rcases Finset.mem_union.mp mz with before|rest
  · exact (pos.1.not_ge ((patch.old.front.schedule.bounded _ before).2.trans patch.old.left.before)).elim
  rcases Finset.mem_union.mp rest with m|last_
  · exact Finset.mem_filter.mpr ⟨m,Ioo_subset_Icc_self pos⟩
  exact (pos.2.not_ge (patch.old.right.after.trans (patch.old.back.schedule.bounded _ last_).1)).elim

theorem FringeInput.exterior (h : FringeInput part prior v l r' T) (bracket : patch.Brackets l r')
    {x : ℝ} (span_ : Spans (UpperChain U) x) (zone : x∈forwardZone S T H)
    (miss : ¬MarkedColumn after_.markerSet x) (out : x∉Ioo a_ b_) :
    v.Outside x ∧ (x<pre_ ∨ post_<x) := by
  have limits := h.guarded bracket
  have off : x∉Icc a_ b_ := by
    intro hx
    have bound : x=a_ ∨ x=b_ := or_iff_not_imp_left.mpr fun ne =>
      hx.2.eq_or_lt.resolve_right (fun lt => out ⟨lt_of_le_of_ne hx.1 (Ne.symm ne),lt⟩)
    obtain ⟨m,mm,eq⟩ := h.limits patch hx bound zone
    exact miss ⟨m,patch.marked mm,eq⟩
  rcases lt_or_ge x a_ with lt|ge
  · have u := patch.old.left.unscanned_left h.shrink span_ zone lt
    have pos := lt_of_le_of_ne u (fun eq => miss (eq.symm ▸ limits.2.1))
    have safe := patch.old.left.left_safe h.first (patch.lowColumn.symm.trans_lt bracket.1)
    exact ⟨.inl ⟨l,h.left,pos.trans_le safe⟩,.inl pos⟩
  have lt : b_<x := lt_of_not_ge (fun le => off ⟨ge,le⟩)
  have u := patch.old.right.unscanned_right h.shrink span_ zone lt
  have pos := lt_of_le_of_ne u (fun eq => miss (eq ▸ limits.2.2))
  have safe := patch.old.right.right_safe h.last (bracket.2.trans_eq patch.highColumn)
  exact ⟨.inr ⟨r',h.right,safe.trans_lt pos⟩,.inr pos⟩

end Historical

end DCH.Merger
