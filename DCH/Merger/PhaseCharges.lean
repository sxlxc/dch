module

public import DCH.Merger.ClippedSite
import Mathlib.Tactic

/-! A trace of the proper splitter events in an ordinary refinement. Its
charged outer intervals are disjoint in order. Every scanned inversion has
its actual equality endpoints, every selection has its two computed ray
hits, and each charged pivot is a different inner vertex. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay TreeSplitter

variable {S T U : Finset Point} {H : Finset Shortcut}
local notation "C" => PointCertificate S T H
local notation "End" => SiteEnd S T H
local notation "A" => UpperChain S
local notation "D" => UpperChain U

inductive PhaseEvent (S T : Finset Point) (H : Finset Shortcut) where
  | selected (lo hi : ℝ) (v : SiteInput S) (c : PointCertificate S T H)
  | inverted (lo hi : ℝ) (v : SiteInput S) (e f : EdgeEquality S T H)

namespace PhaseEvent
local notation "Event" => PhaseEvent S T H

def pivot : Event → SiteInput S | .selected _ _ v _ | .inverted _ _ v _ _ => v

def low : Event → ℝ | .selected _ _ _ c => c.left.1 | .inverted _ _ _ e _ => e.point.1

def high : Event → ℝ | .selected _ _ _ c => c.right.1 | .inverted _ _ _ _ f => f.point.1

def Realized (W : EdgeWindows S U) : Event → Prop
  | .selected lo hi v c => c.origin=v.p ∧
      (shoot (v.probe false) (W lo v.p.1).2.middle.reverse).point = some c.left ∧
      (shoot (v.probe true) (W v.p.1 hi).2.middle).point = some c.right ∧ v.p.1 ∈ Icc lo hi
  | .inverted lo hi v e f => Discovered W lo v.p.1 hi e f

theorem middle (W : EdgeWindows S U) (e : Event) (has : e.Realized W) : e.pivot.p.1 ∈ Icc e.low e.high := by
  cases e with
  | selected _ _ _ c => simpa only [pivot,low,high,←has.1,PointCertificate.interval] using c.origin_mem
  | inverted _ _ _ _ _ => exact ⟨has.left.2.le,has.right.1.le⟩

theorem old_or_new (W : EdgeWindows S U) (e : Event) (has : e.Realized W) :
    (∃ lo hi v c, e = selected lo hi v c ∧ c.origin=e.pivot.p ∧ e.pivot.p ∈ interior (clippedRegion (upperClosure T) H)) ∨
    roof D e.pivot.p.1 < roof A e.pivot.p.1 := by
  cases e with
  | selected l r v c => exact .inl ⟨l,r,v,c,rfl,has.1,has.1 ▸ c.inside⟩
  | inverted l r v e f => exact .inr (has.polarity _ ⟨has.left.2,has.right.1⟩)

end PhaseEvent
local notation "Event" => PhaseEvent S T H

/-- Adjacent events can share equality coordinates. The pivots themselves
are always different and occur strictly inside their own recursive site. -/
structure EventList (W : EdgeWindows S U) (p q : End) (events : List Event) : Prop where
  realized : ∀ e ∈ events, e.Realized W
  fits : ∀ e ∈ events, p.toRight.1 ≤ e.low ∧ e.high ≤ q.toLeft.1
  interior : ∀ e ∈ events, e.pivot.p.1 ∈ Ioo p.point.1 q.point.1
  ordered : events.Pairwise (fun e f => e.high ≤ f.low)
  pivots : events.Pairwise (fun e f => e.pivot.p.1 < f.pivot.p.1)

theorem adjacentEvents {p q l r : End} {W : EdgeWindows S U} {F G : List Event} (e : Event)
    (first : EventList W p l F) (last : EventList W r q G) (real : e.Realized W)
    (l_edge : l.toLeft.1 = e.low) (r_edge : r.toRight.1 = e.high)
    (l_pivot : l.point.1 ≤ e.pivot.p.1) (r_pivot : e.pivot.p.1 ≤ r.point.1)
    (loc : e.pivot.p.1 ∈ Ioo p.point.1 q.point.1) (extent : p.toRight.1 ≤ e.low ∧ e.high ≤ q.toLeft.1) :
    EventList W p q (F ++ e::G) := by
  have middle := e.middle W real
  have hz := middle.1.trans middle.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [List.mem_append,List.mem_cons]
    rintro f (h|rfl|h)
    · exact first.realized f h
    · exact real
    · exact last.realized f h
  · simp only [List.mem_append,List.mem_cons]
    rintro f (h|rfl|h)
    · obtain ⟨a,b⟩ := first.fits f h
      exact ⟨a,b.trans (l_edge ▸ hz.trans extent.2)⟩
    · exact extent
    · obtain ⟨a,b⟩ := last.fits f h
      exact ⟨(extent.1.trans hz).trans (r_edge ▸ a),b⟩
  · simp only [List.mem_append,List.mem_cons]
    rintro f (h|rfl|h)
    · obtain ⟨a,b⟩ := first.interior f h
      exact ⟨a,(b.trans_le l_pivot).trans loc.2⟩
    · exact loc
    · obtain ⟨a,b⟩ := last.interior f h
      exact ⟨loc.1.trans (r_pivot.trans_lt a),b⟩
  · apply List.pairwise_append.mpr ⟨first.ordered,List.pairwise_cons.mpr ⟨fun z h => r_edge ▸ (last.fits z h).1,last.ordered⟩,?_⟩
    intro a ha b hb
    have left := (first.fits a ha).2.trans_eq l_edge
    rcases List.mem_cons.mp hb with rfl | hb
    · exact left
    · exact (left.trans hz).trans (r_edge ▸ (last.fits b hb).1)
  · apply List.pairwise_append.mpr ⟨first.pivots,List.pairwise_cons.mpr ⟨fun z h => r_pivot.trans_lt (last.interior z h).1,last.pivots⟩,?_⟩
    intro a ha b hb
    have left := (first.interior a ha).2.trans_le l_pivot
    rcases List.mem_cons.mp hb with rfl|hb
    · exact left
    · exact left.trans (r_pivot.trans_lt (last.interior b hb).1)

/-- Recursive ownership of the current array view. Inversions additionally
split the two opened pieces at their newly discovered equality columns. -/
inductive Subdivision (S T : Finset Point) (H : Finset Shortcut) : ℝ → ℝ → List (PhaseEvent S T H) → Prop
  | stop (l r : ℝ) : Subdivision S T H l r []
  | selected (l r : ℝ) (v : SiteInput S) (c : PointCertificate S T H) (eq : c.origin = v.p)
      (inside : v.p.1 ∈ Ioo l r) (left : Subdivision S T H l c.origin.1 F) (right : Subdivision S T H c.origin.1 r G) :
      Subdivision S T H l r (F ++ .selected l r v c :: G)
  | inverted (l r : ℝ) (v : SiteInput S) (e f : EdgeEquality S T H)
      (before : e.point.1 ∈ Ico l v.p.1) (after : f.point.1 ∈ Ioc v.p.1 r)
      (left : Subdivision S T H l e.point.1 F) (right : Subdivision S T H f.point.1 r G) :
      Subdivision S T H l r (F ++ .inverted l r v e f :: G)

theorem PhaseRun.subdivision {read : ℝ → SiteInput S} {W : EdgeWindows S U} {p q : End} {xs s bands calls}
    (run : PhaseRun read W p q xs s bands calls) (model : RoofSite S T U H p.point.1 q.point.1) :
    ∃ events : List Event, EventList W p q events ∧ calls ≤ 2*events.length+1 ∧ Subdivision S T H p.point.1 q.point.1 events := by
  induction run with
  | zero _ => exact ⟨[],⟨by simp,by simp,by simp,by simp,by simp⟩,by simp,.stop ..⟩
  | suspend => exact ⟨[],⟨by simp,by simp,by simp,by simp,by simp⟩,by simp,.stop ..⟩
  | @select F m G n p q xs s ch c origin l r _ _ ia ib =>
    obtain ⟨left,hl,wl,al⟩ := ia (model.restrict le_rfl r.1.le)
    obtain ⟨right,hr,wr,ar⟩ := ib (model.restrict l.1.le le_rfl)
    let event : Event := .selected p.point.1 q.point.1 (read ch.cut.x) c
    have shot := shoot_pivot W (read ch.cut.x) c origin l r model
    have loc : event.pivot.p.1 ∈ Ioo p.point.1 q.point.1 := ch.cut.key ▸ ch.cut.interior
    have record := adjacentEvents event hl hr ⟨origin,shot.1,shot.2.1,Ioo_subset_Icc_self loc⟩ rfl rfl
      (congrArg Prod.fst origin).le (congrArg Prod.fst origin).symm.le loc
      ⟨p.exits_ordered _ l,(SiteEnd.selected c).exits_ordered _ r⟩
    exact ⟨_,record,by simp; omega,.selected p.point.1 q.point.1 (read ch.cut.x) c origin loc al ar⟩
  | @invert F m G n p q xs s ch e f hit _ _ ia ib =>
    obtain ⟨left,hl,wl,al⟩ := ia (model.restrict le_rfl (hit.left.2.trans ch.cut.interior.2).le)
    obtain ⟨right,hr,wr,ar⟩ := ib (model.restrict (ch.cut.interior.1.trans hit.right.1).le le_rfl)
    let event : Event := .inverted p.point.1 q.point.1 (read ch.cut.x) e f
    have loc : event.pivot.p.1 ∈ Ioo p.point.1 q.point.1 := ch.cut.key ▸ ch.cut.interior
    have leL : p.toRight.1 ≤ e.point.1 := by
      cases p with
      | equality => exact hit.left.1
      | selected c =>
        have strict : c.origin.1 < e.point.1 := lt_of_le_of_ne hit.left.1 (e.no_vertex c.rays.vertex)
        exact le_of_not_gt (fun bad => e.outside_selected c ⟨c.origin_mem.1.trans_lt strict,bad⟩)
    have leR : f.point.1 ≤ q.toLeft.1 := by
      cases q with
      | equality => exact hit.right.2
      | selected c =>
        have strict : f.point.1 < c.origin.1 := lt_of_le_of_ne hit.right.2 (f.no_vertex c.rays.vertex).symm
        exact le_of_not_gt (fun bad => f.outside_selected c ⟨bad,strict.trans_le c.origin_mem.2⟩)
    have record := adjacentEvents event hl hr (by simpa only [PhaseEvent.Realized,event,ch.cut.key] using hit) rfl rfl
      (by simpa only [SiteEnd.point,PhaseEvent.pivot,event,ch.cut.key] using hit.left.2.le) (by simpa only [SiteEnd.point,PhaseEvent.pivot,event,ch.cut.key] using hit.right.1.le) loc ⟨leL,leR⟩
    exact ⟨_,record,by simp; omega,.inverted p.point.1 q.point.1 (read ch.cut.x) e f (by simpa only [ch.cut.key] using hit.left)
      (by simpa only [ch.cut.key] using hit.right) al ar⟩

theorem PhaseRun.charges {read : ℝ → SiteInput S} {W : EdgeWindows S U} {p q : End} {xs s bands calls}
    (run : PhaseRun read W p q xs s bands calls) (model : RoofSite S T U H p.point.1 q.point.1) :
    ∃ events : List Event, EventList W p q events ∧ calls ≤ 2*events.length+1 := by
  obtain ⟨events,valid,cost,_⟩ := run.subdivision model
  exact ⟨events,valid,cost⟩

end DCH.Merger
