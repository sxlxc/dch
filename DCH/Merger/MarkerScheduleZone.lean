module

public import DCH.Merger.MarkerScheduleTrim
public import DCH.Merger.ReestablishFringeInput
import Mathlib.Tactic

/-! Every emitted forward gap inside the archive span lies in the forward polarity. A reversed margin remains reversed when the edited hull shrinks. -/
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

theorem Sites.gap_zone (s : Sites tab p q) {m : Gap} {x : ℝ}
    (mm : m∈s.markerGaps) (h : x∈m.slab) (inside : x∈Ioo p.point.1 q.point.1) :
    x∈forwardZone S T H := by
  induction s with
  | done z => exact (lt_irrefl _ (inside.1.trans inside.2)).elim
  | @step i j k cell tail ih =>
    rw [markerGaps,List.mem_append] at mm
    cases cell with
    | reverse e f width sign =>
      have mem : m∈tail.markerGaps := mm.resolve_left (by simp [SiteEnd.own,Cell.markerGaps])
      have low := (tail.schedule.bounded _ (tail.schedule.ends _ mem).1).1
      exact ih mem ⟨low.trans_lt h.1,inside.2⟩
    | forward _ _ saved sound width =>
      rcases le_or_gt x j.point.1 with early|late
      · exact sound.2 x ⟨inside.1.le,early⟩
      refine ih (mm.resolve_left ?_) ⟨late,inside.2⟩
      intro mem
      have cap : i.toRight.1≤j.toLeft.1 := i.exits_ordered j saved.valid.2.1
      have bound : j.toLeft.1≤j.point.1 := neg_le_neg_iff.mp (owner_before true j)
      have stop : m.hi.1≤j.toLeft.1 := by
        rcases List.mem_append.mp mem with own|edge
        · have here := i.own_schedule (Z:=∅)
          exact (here.bounded _ (here.ends _ own).2).2.trans cap
        · have here := MarkerSchedule.site (Z:=∅) (S:=S) (T:=T) (H:=H)
            ⟨_,_,sound.1.some⟩ cap
          exact (here.bounded _ (here.ends _ edge).2).2
      exact late.not_ge (h.2.le.trans (stop.trans bound))

variable {V : Finset Point} {i j : SiteEnd S V H}

theorem Margin.negative (margin : Margin i j) (shrink : upperClosure T⊆upperClosure V) {x : ℝ}
    (span_ : Spans (UpperChain (discretize T H)) x) (pos : x∈Ioo i.point.1 j.point.1) :
    x∉forwardZone S T H := by
  cases margin with
  | same => exact (lt_irrefl _ (pos.1.trans pos.2)).elim
  | inverted e f width rev =>
    have curr : (x,roof (UpperChain (discretize T H)) x)∈upperClosure (discretize T H) :=
      closure_iff_roof.mpr ⟨span_,le_rfl⟩
    rw [discretize_exact] at curr
    have prior := clippedRegion_mono shrink H curr
    rw [←discretize_exact] at prior
    exact ((closure_iff_roof.mp prior).2.trans_lt (rev x pos)).not_ge

theorem Sites.no_left_crossing (s : Sites tab p q) {u : ℝ}
    (early : p.point.1<u) (late : u<q.point.1)
    (reverse : ∀x∈Ioo p.point.1 u,x∉forwardZone S T H) :
    ∀m∈s.markerGaps,u∉m.slab := by
  intro m mm h
  obtain ⟨x,l,r⟩ := exists_between (max_lt early h.1)
  exact reverse x ⟨(le_max_left ..).trans_lt l,r⟩
    (s.gap_zone mm ⟨(le_max_right ..).trans_lt l,r.trans h.2⟩ ⟨(le_max_left ..).trans_lt l,r.trans late⟩)

theorem Sites.no_right_crossing (s : Sites tab p q) {u : ℝ}
    (early : p.point.1<u) (late : u<q.point.1)
    (reverse : ∀x∈Ioo u q.point.1,x∉forwardZone S T H) :
    ∀m∈s.markerGaps,u∉m.slab := by
  intro m mm h
  obtain ⟨x,l,r⟩ := exists_between (lt_min late h.2)
  exact reverse x ⟨l,r.trans_le (min_le_left ..)⟩
    (s.gap_zone mm ⟨h.1.trans l,r.trans_le (min_le_right ..)⟩ ⟨early.trans l,r.trans_le (min_le_left ..)⟩)

end Historical

end DCH.Merger
