module

public import DCH.Merger.ExchangeRecords
public import DCH.Merger.ExchangeGeometry
import Mathlib.Tactic

/-! An old reverse streak is already a sequence of consecutive ordinary
sites when viewed from the other input. No ray query or gap refinement
is required to read those same records as a prefix in the other view. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex
open scoped Classical

namespace Exchange
variable {S T : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {other : CandidateTable T}
local notation "P" => SiteEnd S T G
local notation "Q" => SiteEnd T S K
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "A" => discretize T G
local notation "B" => discretize S K

theorem stored_loop {p : P} (h : HeldSites table p p) : stored h=[] := by
  cases h with
  | done => rfl
  | step c tail => exact (c.order.1.not_ge tail.order).elim

theorem prepend {a b c : Q} (h : HeldSites other a b) (model : RoofSite T S B K a.point.1 b.point.1)
    (s : Sites other b c) (r : Opposite (K:=G) table s.bands) :
    ∃ (t : Sites other a c) (u : Opposite (K:=G) table t.bands),
      inside t=(stored h).map Record.active ++ inside s ∧ outside u=outside r := by
  induction h with
  | done => exact ⟨s,r,rfl,rfl⟩
  | @step p q z cell tail ih =>
    have width := cell.order.1
    obtain ⟨t,u,eq,flat⟩ := ih (model.restrict width.le le_rfl) s r
    let arc := cell.active
    have sound : (Band.normal p q).Sound B :=
      ⟨SiteEnd.covered_gap p q arc.valid.2.1 (arc.valid.1.search_covered arc.valid.2.2.1 arc.valid.2.2.2),
       arc.bandSound (model.restrict le_rfl tail.order)⟩
    refine ⟨.step (.forward p q arc sound width) t,.forward p q u,?_,flat⟩
    change ⟨p,q,.payload arc⟩ :: inside t = ⟨p,q,.payload arc⟩ :: ((stored tail).map Record.active ++ inside s)
    rw [eq]

/-- Closing the ordinary run at the next equality creates one inverted
band in the other view. Its saved cells stay in their original order. -/
theorem finish {e f : X} {x y : Y} {c : Q} (h : HeldSites table (.equality e) (.equality f))
    (lo : x.point=e.point) (hi : y.point=f.point)
    (width : e.point.1<f.point.1) (neg : Ioo e.point.1 f.point.1 ⊆ reverseZone T S K)
    (s : Sites other (.equality y) c) (r : Opposite (K:=G) table s.bands) :
    ∃ (t : Sites other (.equality x) c) (u : Opposite (K:=G) table t.bands),
      inside t=inside s ∧ outside u=stored h++outside r := by
  have w : x.point.1<y.point.1 := by rwa [lo,hi]
  have n : ∀ z∈Ioo x.point.1 y.point.1, roof (UpperChain B) z < roof (UpperChain T) z := by
    rw [lo,hi]
    exact fun _ pos => neg pos
  exact ⟨.step (.reverse x y w n) s,.reverse x y e f lo.symm hi.symm h r,rfl,rfl⟩

end Exchange

end DCH.Merger
