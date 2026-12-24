module

public import DCH.Merger.BackwardScan
import Mathlib.Tactic

/-! Discover a complete inverted streak from an interior splitter pivot.
Starting from the pivot alignment, the two scans stop at the final
contact on the left and the first contact on the right. This also
handles a zero-width contact at a vertex and coincidence away from the
pivot. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set

def RoofMeeting (A B : List Point) (lo hi : ℝ) (p : Point) :=
  p.1 ∈ Icc lo hi ∧ p.2 = roof A p.1 ∧ p.2 = roof B p.1

theorem backward_roofs {A B : List Point} (ha : A.Pairwise (fun p q => p.1 < q.1))
    (hb : B.Pairwise (fun p q => p.1 < q.1)) {lo hi : ℝ} (a : Window (edges A) lo hi)
    (b : Window (edges B) lo hi) (dom : ∀ x ∈ Icc lo hi, Spans A x ∧ Spans B x) :
    Latest (RoofMeeting A B lo hi) (scanBackward lo hi a.middle.reverse b.middle.reverse).hit := by
  obtain ⟨va,oa⟩ := a.valid_ordered ha
  obtain ⟨vb,ob⟩ := b.valid_ordered hb
  have spec := scanBackward_correct lo hi a.middle.reverse b.middle.reverse (List.pairwise_reverse.mpr oa)
    (List.pairwise_reverse.mpr ob) (by simpa) (by simpa)
  have eq (p : Point) : Meeting a.middle.reverse b.middle.reverse lo hi p ↔ RoofMeeting A B lo hi p := by
    apply and_congr_right
    intro h
    have graph (L : List Edge) : Graph L.reverse p ↔ Graph L p := by simp [Graph]
    rw [graph,graph,a.graph h,b.graph h,graph_roof ha,graph_roof hb]
    exact ⟨fun h => ⟨h.1.2,h.2.2⟩,fun h' => ⟨⟨(dom _ h).1,h'.1⟩,⟨(dom _ h).2,h'.2⟩⟩⟩
  cases h : (scanBackward lo hi a.middle.reverse b.middle.reverse).hit <;>
    rw [h] at spec <;> simpa only [Latest,eq] using spec

theorem sign_change {A B : List Point} (ha : A.Pairwise (fun p q => p.1 < q.1))
    (hb : B.Pairwise (fun p q => p.1 < q.1)) {lo hi : ℝ} (le : lo ≤ hi)
    (change : (roof A lo ≤ roof B lo ∧ roof B hi ≤ roof A hi) ∨
      (roof B lo ≤ roof A lo ∧ roof A hi ≤ roof B hi)) : ∃ q, RoofMeeting A B lo hi q := by
  let diff := fun z => roof A z-roof B z
  have cont : Continuous diff := (roof_continuous ha).sub (roof_continuous hb)
  have witness : ∃ z ∈ Icc lo hi, diff z = 0 := by
    rcases change with ⟨neg,pos⟩ | ⟨pos,neg⟩
    · exact intermediate_value_Icc le cont.continuousOn (show 0 ∈ Icc (diff lo) (diff hi) from
        ⟨sub_nonpos.mpr neg,sub_nonneg.mpr pos⟩)
    · exact intermediate_value_Icc' le cont.continuousOn (show 0 ∈ Icc (diff hi) (diff lo) from
        ⟨sub_nonpos.mpr neg,sub_nonneg.mpr pos⟩)
  obtain ⟨z,hz,eq'⟩ := witness
  exact ⟨(z,roof A z),hz,rfl,sub_eq_zero.mp eq'⟩

/-- Ordinary finite-roof branch of Refine under the hypothesis "B above A".
The bracket can have equality or correctly oriented alignment at either
outer end. Cost is charged only to the two consumed prefixes on each side. -/
theorem discoverInvertedStreak {A B : List Point}
    (ha : A.Pairwise (fun p q => p.1 < q.1)) (hb : B.Pairwise (fun p q => p.1 < q.1))
    {lo x hi : ℝ} (loc : x ∈ Icc lo hi)
    (aL : Window (edges A) lo x) (bL : Window (edges B) lo x)
    (aR : Window (edges A) x hi) (bR : Window (edges B) x hi)
    (dom : ∀ z ∈ Icc lo hi, Spans A z ∧ Spans B z)
    (outerL : roof A lo ≤ roof B lo) (outerR : roof A hi ≤ roof B hi)
    (inversion : roof B x < roof A x) :
    let l := scanBackward lo x aL.middle.reverse bL.middle.reverse
    let r := scanInversion x hi aR.middle bR.middle
    ∃ u v, l.hit = some u ∧ r.hit = some v ∧ RoofMeeting A B lo x u ∧ RoofMeeting A B x hi v ∧
      u.1 < x ∧ x < v.1 ∧ (∀ z ∈ Ioo u.1 v.1, roof B z < roof A z) ∧
      l.visits + r.visits + l.left.length + l.right.length + r.left.length + r.right.length ≤
        aL.middle.length + bL.middle.length + aR.middle.length + bR.middle.length + 2 := by
  let l := scanBackward lo x aL.middle.reverse bL.middle.reverse
  let r := scanInversion x hi aR.middle bR.middle
  have lhs : Latest (RoofMeeting A B lo x) l.hit := backward_roofs ha hb aL bL
    (fun z hz => dom z ⟨hz.1,hz.2.trans loc.2⟩)
  have rhs : Earliest (RoofMeeting A B x hi) r.hit := invertedScan_roofs ha hb aR bR
    (fun z hz => dom z ⟨loc.1.trans hz.1,hz.2⟩)
  obtain ⟨ptL,hitL⟩ := sign_change ha hb loc.1 (.inl ⟨outerL,inversion.le⟩)
  obtain ⟨ptR,hitR⟩ := sign_change ha hb loc.2 (.inr ⟨inversion.le,outerR⟩)
  cases lhit : l.hit with
  | none => rw [lhit] at lhs; exact (lhs ptL hitL).elim
  | some u =>
    cases rhit : r.hit with
    | none => rw [rhit] at rhs; exact (rhs ptR hitR).elim
    | some v =>
      rw [lhit] at lhs
      rw [rhit] at rhs
      have left : u.1 < x := lt_of_le_of_ne lhs.1.1.2 (fun eq => inversion.ne' (eq ▸ lhs.1.2.1.symm.trans lhs.1.2.2))
      have right : x < v.1 := lt_of_le_of_ne rhs.1.1.1 (fun eq => inversion.ne' (eq.symm ▸ rhs.1.2.1.symm.trans rhs.1.2.2))
      refine ⟨u,v,lhit,rhit,lhs.1,rhs.1,left,right,?_,?_⟩
      · intro z hz
        by_contra! hn
        rcases le_total z x with before | after
        · obtain ⟨w,m⟩ := sign_change ha hb before (.inl ⟨hn,inversion.le⟩)
          have later := lhs.2 w ⟨⟨lhs.1.1.1.trans (hz.1.le.trans m.1.1),m.1.2⟩,m.2⟩
          exact hz.1.not_ge (m.1.1.trans later)
        · obtain ⟨w,m⟩ := sign_change ha hb after (.inr ⟨inversion.le,hn⟩)
          have earlier := rhs.2 w ⟨⟨m.1.1,m.1.2.trans (hz.2.le.trans rhs.1.1.2)⟩,m.2⟩
          exact hz.2.not_ge (earlier.trans m.1.2)
      · have payL := scanBackward_cost lo x aL.middle.reverse bL.middle.reverse
        change l.visits + l.left.length + l.right.length ≤ _ at payL
        simp only [List.length_reverse] at payL
        have payR := (scanInversion_cost x hi aR.middle bR.middle).2.2
        change r.visits + r.left.length + r.right.length ≤ _ at payR
        change l.visits + r.visits + l.left.length + l.right.length + r.left.length + r.right.length ≤ _
        omega

end DCH.Merger.Overlay
