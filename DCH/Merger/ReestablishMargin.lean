module

public import DCH.Merger.ReestablishOuterCall
import Mathlib.Tactic

/-! Expose the exact old reverse cell preceding or following an inward
guard. The residual wings terminate on the exterior side of the true
packet anchor, so all their records can be reused. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
variable {S V : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "E" => EdgeEquality S V G
local notation "Prior" => discretize V G

inductive Margin : Old → Old → Type
  | same (p : Old) : Margin p p
  | inverted (e f : E) (width : e.point.1<f.point.1)
      (reverse : ∀ x∈Ioo e.point.1 f.point.1, roof (UpperChain Prior) x<roof (UpperChain S) x) : Margin (.equality e) (.equality f)

def Margin.sites {p q : Old} (t : CandidateTable S) : Margin p q → Sites t p q
  | .same p => .done p
  | .inverted e f width reverse => .step (.reverse e f width reverse) (.done _)

theorem Margin.energy {p q : Old} (w : Margin p q) : (w.sites table).energy=0 := by cases w <;> rfl

theorem Sites.append_done {p q : Old} (s : Sites table p q) : s.append (.done q)=s := by
  induction s with | done => rfl | step c t ih => exact congrArg (Sites.step c) ih

theorem Sites.closed_loop {p : Old} (s : Sites table p p) : s=.done p := by
  cases s with
  | done => rfl
  | step c t => exact (c.width.not_ge t.order).elim

theorem Sites.find_reverse {a b : Old} (s : Sites table a b) {e f : E}
    (member : SiteBand.reversed (.equality e) (.equality f)∈s.bands) :
    ∃ (head : Sites table a (.equality e)) (tail : Sites table (.equality f) b) (w : e.point.1<f.point.1)
      (h : ∀ x∈Ioo e.point.1 f.point.1, roof (UpperChain Prior) x<roof (UpperChain S) x),
      s=head.append (.step (.reverse e f w h) tail) := by
  induction s with
  | done => cases member
  | step c t ih =>
    rcases List.mem_cons.mp member with eq|h
    · cases c with
      | forward => cases eq
      | reverse i j w rev => cases eq; exact ⟨.done _,t,w,rev,rfl⟩
    · obtain ⟨a,b,w,rev,where_⟩ := ih h
      exact ⟨.step c a,b,w,rev,congrArg (Sites.step c) where_⟩

theorem Sites.Local.left_margin {a b p q : Old} {all : Sites table a b} (s : all.Local p q) {x center : ℝ}
    (begins : a.point.1≤x) (choice : Choice false all.certs all.equalities x center p) :
    ∃ (u : Old) (head : Sites table a u) (w : Margin u p), u.toRight.1≤x ∧ s.before=head.append (w.sites table) := by
  cases choice with
  | outside n dir => exact ⟨_,s.before,.same _,n.2.1,s.before.append_done.symm⟩
  | inside old inc arc near neg =>
    have fx : x<old.point.1 := arc.1
    obtain ⟨e,f,mb,_,fr,interval,rev⟩ := s.before.negative_band ⟨begins,fx.le⟩ (lt_of_not_ge neg)
    have globally : SiteEnd.equality f∈ends all.certs all.equalities := by
      apply (all.index _).mpr
      rw [s.same,Sites.append_records]
      exact (List.mem_cons.mp fr).elim (fun h => List.mem_cons.mpr (.inl h)) (fun h => List.mem_cons_of_mem _ (List.mem_append_left _ h))
    have le := near.2.2 (.equality f) globally (neg_le_neg interval.2.le)
    have oldFirst : old.point.1≤f.point.1 := neg_le_neg_iff.mp le
    have fLast : f.point.1≤old.point.1 := (List.mem_cons.mp fr).elim
      (fun h => (congrArg (fun z : Old => z.point.1) h).le.trans s.before.order) (fun h => (s.before.record_range _ h).2)
    obtain rfl : f=old := SiteEnd.equality.inj (SiteEnd.column_injective (a₁:=SiteEnd.equality f) (a₂:=SiteEnd.equality old) (fLast.antisymm oldFirst))
    obtain ⟨head,tail,width,neg,repr⟩ := s.before.find_reverse mb
    rw [tail.closed_loop] at repr
    exact ⟨_,head,.inverted e f width neg,interval.1.le,repr⟩

theorem Sites.Local.right_margin {a b p q : Old} {all : Sites table a b} (s : all.Local p q) {x center : ℝ}
    (ends_ : x≤b.point.1) (choice : Choice true all.certs all.equalities x center q) :
    ∃ (u : Old) (tail : Sites table u b) (w : Margin q u), x≤u.toLeft.1 ∧ s.after=(w.sites table).append tail := by
  cases choice with
  | outside n dir => exact ⟨_,s.after,.same _,neg_le_neg_iff.mp n.2.1,rfl⟩
  | inside old inc arc near neg =>
    have ex : old.point.1<x := neg_lt_neg_iff.mp arc.1
    obtain ⟨e,f,mb,em,_,interval,rev⟩ := s.after.negative_band ⟨ex.le,ends_⟩ (lt_of_not_ge neg)
    have globally : SiteEnd.equality e∈ends all.certs all.equalities := by
      rcases List.mem_cons.mp em with eq|h
      · exact (congrArg (·∈ends all.certs all.equalities) eq).mpr inc
      · apply (all.index _).mpr
        rw [s.same,Sites.append_records,Sites.append_records]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ h))
    have oldLast : e.point.1≤old.point.1 := near.2.2 (.equality e) globally interval.1.le
    have eFirst : old.point.1≤e.point.1 := (List.mem_cons.mp em).elim
      (fun h => (congrArg (fun z : Old => z.point.1) h).symm.le) (fun h => (s.after.record_range _ h).1.le)
    obtain rfl : e=old := SiteEnd.equality.inj (SiteEnd.column_injective (a₁:=SiteEnd.equality e) (a₂:=SiteEnd.equality old) (oldLast.antisymm eFirst))
    obtain ⟨head,tail,width,neg,repr⟩ := s.after.find_reverse mb
    rw [head.closed_loop] at repr
    exact ⟨_,tail,.inverted e f width neg,interval.2.le,repr⟩

end DCH.Merger.Historical
