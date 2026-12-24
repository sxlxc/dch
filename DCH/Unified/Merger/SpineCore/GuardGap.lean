module
public import DCH.Unified.Merger.SpineCore.Marks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Seek
open Overlay Historical Set GuardIndex Init
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {v : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners v}
  {a e p q : SiteEnd S V H} {table : CandidateTable S} {d : Bool} {y mid : ℝ}
  {A I : Inputs} {x : Data} {b : Bool} {c : Columns} {z : SiteData}
open Cross (Stu Model)
variable {w : History.Guarded τ S V T H L ss us v l r own} {query : Point} {bound : ℝ}

theorem unclip (P : History.Pair τ S V H L ss us)
    (pos : y ∈ Icc P.e.point.1 P.f.point.1)
    (neg : roof (UpperChain (discretize V H)) y < roof (UpperChain S) y) :
    roof (UpperChain V) y < roof (UpperChain S) y := by
  obtain ⟨s,t⟩ := P.strip.domains _ pos
  by_contra! le
  have pt : (y,roof (UpperChain S) y) ∈ upperClosure S :=
    closure_iff_roof.mpr ⟨Rim.span s,le_rfl⟩
  have mem := (clipped_classification P.strip.front pt).1.mpr (closure_iff_roof.mpr ⟨Rim.span t,le⟩)
  rw [←discretize_exact] at mem
  exact neg.not_ge (closure_iff_roof.mp mem).2

def Gap (S V : Finset Point) (d : Bool) (y bound : ℝ) :=
  ∀ t, key d t ∈ Ioo (key d y) (key d bound) → roof (UpperChain V) t < roof (UpperChain S) t

theorem gap (P : History.Pair τ S V H L ss us)
    (ch : Historical.Choice d P.archive.certs P.archive.equalities y mid p)
    (pos : y ∈ Icc P.e.point.1 P.f.point.1) (lt : key d y < key d p.point.1) :
    Gap S V d y p.point.1 := by
  cases ch with
  | outside near => exact (lt.not_ge ((owner_before d _).trans near.2.1)).elim
  | inside e _ _ close neg =>
    obtain ⟨i,j,_,_,lo,hi,bad,left,right⟩ := P.archive.inside_contacts pos (lt_of_not_ge neg)
    intro t ht
    cases d
    · have le : e.point.1 ≤ j.point.1 := neg_le_neg_iff.mp (close.2.2 _ right.1 right.2.1)
      have m : t ∈ Ioo i.point.1 j.point.1 := ⟨lo.trans ht.1,lt_of_lt_of_le ht.2 le⟩
      exact unclip P ⟨(P.range i).1.trans m.1.le,m.2.le.trans (P.range j).2⟩ (bad t m)
    have le : i.point.1 ≤ e.point.1 := close.2.2 _ left.1 left.2.1
    have m : t ∈ Ioo i.point.1 j.point.1 :=
      ⟨le.trans_lt (neg_lt_neg_iff.mp ht.2),(neg_lt_neg_iff.mp ht.1).trans hi⟩
    exact unclip P ⟨(P.range i).1.trans m.1.le,m.2.le.trans (P.range j).2⟩ (bad t m)

theorem gap_side (m : Model τ A I x c) (mz : z ∈ spine x)
    (sign : Gap (Stu A (!b)) (Stu A b) d y bound) (lt : key d y < key d bound)
    (edge : Pin.column c (!d) z = bound) : z.polarity = b := by
  by_contra ne
  have pol : z.polarity = !b := by cases b <;> simpa using ne
  have low := m.band mz pol
  rw [Bool.not_not] at low
  have width := m.shape.order.width z mz
  cases d
  · change c.hi z = bound at edge
    obtain ⟨t,mem,hi⟩ := exists_between (max_lt (show y < bound from lt) (width.trans_eq edge))
    exact lt_asymm (low _ ⟨(max_lt_iff.mp mem).2,hi.trans_eq edge.symm⟩)
      (sign t ⟨(max_lt_iff.mp mem).1,hi⟩)
  change c.lo z = bound at edge
  obtain ⟨t,lo,mem⟩ := exists_between (lt_min (show bound < y from neg_lt_neg_iff.mp lt)
    (edge.symm.trans_lt width))
  exact lt_asymm (low _ ⟨edge.trans_lt lo,(lt_min_iff.mp mem).2⟩)
    (sign t ⟨neg_lt_neg (lt_min_iff.mp mem).1,neg_lt_neg lo⟩)

end Seek

end DCH.Unified.Merger.SpineCore
