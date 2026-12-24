module

public import DCH.Merger.InversionScan
public import DCH.Merger.LocalEquality
public import DCH.Merger.Potential
import Mathlib.Tactic

/-! A scan over the incident edges at an inverted alignment stops exactly
at the first equality. Throughout the consumed interval the inner roof
lies strictly above the opposite roof. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set

theorem Window.valid_ordered {P : List Point} {lo hi : ℝ} (w : Window (edges P) lo hi)
    (sorted : P.Pairwise (fun p q => p.1 < q.1)) :
    (∀ e ∈ w.middle, e.Valid) ∧ w.middle.Pairwise Edge.Before := by
  obtain ⟨valid,ordered⟩ := edges_ordered sorted
  rw [w.split] at ordered valid
  exact ⟨fun e h => valid e (by simp [h]),(List.pairwise_append.mp (List.pairwise_append.mp ordered).1).2.1⟩

/-- Semantic specification in roof coordinates for a scan started at the
site's incident edges. A touching or overlapping edge pair also stops it. -/
theorem invertedScan_roofs {A B : List Point} (ha : A.Pairwise (fun p q => p.1 < q.1))
    (hb : B.Pairwise (fun p q => p.1 < q.1)) {lo hi : ℝ} (a : Window (edges A) lo hi)
    (b : Window (edges B) lo hi) (dom : ∀ x ∈ Icc lo hi, Spans A x ∧ Spans B x) :
    Earliest (fun p => p.1 ∈ Icc lo hi ∧ p.2 = roof A p.1 ∧ p.2 = roof B p.1)
      (scanInversion lo hi a.middle b.middle).hit := by
  obtain ⟨va,oa⟩ := a.valid_ordered ha
  obtain ⟨vb,ob⟩ := b.valid_ordered hb
  apply (earliest_congr (P := Meeting a.middle b.middle lo hi) ?_).mp
    (scanInversion_correct lo hi a.middle b.middle oa ob va vb)
  intro p
  apply and_congr_right
  intro h
  rw [a.graph h,b.graph h,graph_roof ha,graph_roof hb]
  exact ⟨fun h => ⟨h.1.2,h.2.2⟩,fun h' => ⟨⟨(dom _ h).1,h'.1⟩,⟨(dom _ h).2,h'.2⟩⟩⟩

def beforeFirst (hit : Option Point) (x : ℝ) : Prop := ∀ p ∈ hit, x < p.1

theorem invertedScan_prefix {A B : List Point} (ha : A.Pairwise (fun p q => p.1 < q.1))
    (hb : B.Pairwise (fun p q => p.1 < q.1)) {lo hi : ℝ} (a : Window (edges A) lo hi)
    (b : Window (edges B) lo hi) (dom : ∀ x ∈ Icc lo hi, Spans A x ∧ Spans B x)
    (inverted : roof B lo < roof A lo) (x : ℝ) (h : x ∈ Icc lo hi)
    (early : beforeFirst (scanInversion lo hi a.middle b.middle).hit x) :
    roof B x < roof A x := by
  have first := invertedScan_roofs ha hb a b dom
  let diff := fun z => roof A z - roof B z
  have cont : Continuous diff := (roof_continuous ha).sub (roof_continuous hb)
  by_contra! hn
  obtain ⟨z,hz,hzero⟩ := intermediate_value_Icc' h.1 cont.continuousOn
    (show (0:ℝ) ∈ Icc (diff x) (diff lo) from ⟨sub_nonpos.mpr hn,sub_nonneg.mpr inverted.le⟩)
  have meet : z ∈ Icc lo hi ∧ roof A z = roof A z ∧ roof A z = roof B z :=
    ⟨⟨hz.1,hz.2.trans h.2⟩,rfl,sub_eq_zero.mp hzero⟩
  cases eq : (scanInversion lo hi a.middle b.middle).hit with
  | none => rw [eq] at first; exact first (z,roof A z) meet
  | some p =>
    rw [eq] at first early
    exact (early p rfl).not_ge ((first.2 (z,roof A z) meet).trans hz.2)

/-- Each old unselected, locally inner input read strictly in the inverted
prefix loses at least its selection reserve in the new certificate. This
uses original roofs; shortcut removal needs the geometric certificate that
the newly inverted region is outside the uncut opposite chain as well. -/
theorem invertedScan_credit {S T U Q Q' : Finset Point} {lo hi : ℝ}
    (a : Window (edges (UpperChain S)) lo hi) (b : Window (edges (UpperChain U)) lo hi)
    (dom : ∀ x ∈ Icc lo hi, Spans (UpperChain S) x ∧ Spans (UpperChain U) x)
    (inv : roof (UpperChain U) lo < roof (UpperChain S) lo) {p : Point}
    (old : p ∈ interior (upperClosure T)) (input : p ∈ S) (notChosen : p ∉ Q)
    (onRoof : Graph (edges (UpperChain S)) p) (inSite : p.1 ∈ Icc lo hi)
    (early : beforeFirst (scanInversion lo hi a.middle b.middle).hit p.1) (csp : ℕ) :
    (phase S U Q' p).credit csp + csp + 1 ≤ (phase S T Q p).credit csp := by
  have inverted := invertedScan_prefix (upperChain_increasing S) (upperChain_increasing U) a b dom inv p.1 inSite early
  have y := ((graph_roof (upperChain_increasing S) p).mp onRoof).2
  have outside : p ∉ interior (upperClosure U) := fun h =>
    (interior_iff_roof.mp h).2.not_ge (inverted.le.trans_eq y.symm)
  simp only [phase,input,not_true_eq_false,ite_false,old,notChosen,ite_true,outside]
  split <;> simp [Phase.credit] <;> omega

end DCH.Merger.Overlay
