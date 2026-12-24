module

public import DCH.Merger.ProtectedExits
import Mathlib.Tactic

/-! # The four-segment aggressiveness test

Between the bounding markers of a streak, a run of three clipped vertices
must straddle a marker. On four consecutive supported segments this marker
is on the actual outer arc, including the three junction columns.
-/

@[expose] public section
noncomputable section
namespace DCH.MarkerGap
open Set
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {M : Finset (MarkerGap S T H)}

/-- Consecutive marker columns in this streak have a recorded certificate. -/
def Covers (M : Finset (MarkerGap S T H)) (E : Finset Point) : Prop :=
  ∀ l ∈ E, ∀ r ∈ E, l.1 < r.1 → (∀ q ∈ E, q.1 ∉ Ioo l.1 r.1) →
    ∃ m ∈ M, m.lo.1 = l.1 ∧ m.hi.1 = r.1

theorem marker_among_three {E : Finset Point} (covers : Covers M E)
    (disj : (M : Set (MarkerGap S T H)).PairwiseDisjoint slab) {b c d : Point}
    (vb : b ∈ ClippedChain T (family M)) (vc : c ∈ ClippedChain T (family M))
    (vd : d ∈ ClippedChain T (family M)) (bc : b.1 < c.1) (cd : c.1 < d.1)
    (left : ∃ l ∈ E, l.1 ≤ b.1) (right : ∃ r ∈ E, d.1 ≤ r.1) :
    ∃ q ∈ E, q.1 ∈ Icc b.1 d.1 := by
  by_contra! miss
  obtain ⟨l,hl,hmax⟩ := (E.filter (fun q => q.1 ≤ b.1)).exists_max_image Prod.fst
    (Finset.filter_nonempty_iff.mpr left)
  obtain ⟨r,hr,hmin⟩ := (E.filter (fun q => d.1 ≤ q.1)).exists_min_image Prod.fst
    (Finset.filter_nonempty_iff.mpr right)
  obtain ⟨hl,lb⟩ := Finset.mem_filter.mp hl
  obtain ⟨hr,dr⟩ := Finset.mem_filter.mp hr
  have bd := bc.trans cd
  have lb' : l.1 < b.1 := lt_of_le_of_ne lb (fun eq => miss l hl ⟨eq.ge,eq ▸ bd.le⟩)
  have dr' : d.1 < r.1 := lt_of_le_of_ne dr (fun eq => miss r hr ⟨eq ▸ bd.le,eq.ge⟩)
  have adj (q : Point) (hq : q ∈ E) (bt : q.1 ∈ Ioo l.1 r.1) : False := by
    by_cases le : q.1 ≤ b.1
    · exact bt.1.not_ge (hmax q (Finset.mem_filter.mpr ⟨hq,le⟩))
    by_cases ge : d.1 ≤ q.1
    · exact bt.2.not_ge (hmin q (Finset.mem_filter.mpr ⟨hq,ge⟩))
    exact miss q hq ⟨le_of_not_ge le,le_of_not_ge ge⟩
  obtain ⟨m,hm,ml,mr⟩ := covers _ hl _ hr ((lb'.trans bd).trans dr') adj
  obtain ⟨L,len,mem⟩ := clippedVertices_sparse disj hm
  have put (p : Point) (v : p ∈ ClippedChain T (family M)) (span : p.1 ∈ Icc b.1 d.1) : p ∈ L :=
    (mem p).mpr ⟨v,by simpa [slab,ml,mr] using And.intro (lb'.trans_le span.1) (span.2.trans_lt dr')⟩
  have card : ({b,c,d} : Finset Point).card = 3 := by
    have h₁ : b ≠ c := fun eq => bc.ne (congrArg Prod.fst eq)
    have h₂ : b ≠ d := fun eq => bd.ne (congrArg Prod.fst eq)
    have h₃ : c ≠ d := fun eq => cd.ne (congrArg Prod.fst eq)
    simp [h₁,h₂,h₃]
  have sub : ({b,c,d} : Finset Point) ⊆ L.toFinset := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,List.mem_toFinset]
    exact ⟨put _ vb ⟨le_rfl,bd.le⟩,put _ vc ⟨bc.le,cd.le⟩,put _ vd ⟨bd.le,le_rfl⟩⟩
  have bound := (Finset.card_le_card sub).trans (List.toFinset_card_le L)
  omega

/-- For four consecutive finite segments on the shortened outer streak,
one contains a genuine boundary marker. Three junction vertices suffice
even when an extreme segment ends on a vertical side. -/
theorem four_segments {E : Finset Point} (covers : Covers M E)
    (disj : (M : Set (MarkerGap S T H)).PairwiseDisjoint slab)
    (marker : ∀ q ∈ E, q ∈ frontier (clippedRegion (upperClosure T) (family M)))
    (ab bc cd de : SupportedEdge (clippedRegion (upperClosure T) (family M)))
    (bf : ab.b = bc.a) (cf : bc.b = cd.a) (df : cd.b = de.a)
    (vb : bc.a ∈ ClippedChain T (family M)) (vc : bc.b ∈ ClippedChain T (family M))
    (vd : cd.b ∈ ClippedChain T (family M))
    (left : ∃ l ∈ E, l.1 ≤ bc.a.1) (right : ∃ r ∈ E, cd.b.1 ≤ r.1) :
    ∃ q ∈ E, q ∈ segment ℝ bc.a bc.b ∨ q ∈ segment ℝ cd.a cd.b := by
  have lt : bc.b.1 < cd.b.1 := cf ▸ cd.ordered
  obtain ⟨q,hq,lo,hi⟩ := marker_among_three covers disj vb vc vd bc.ordered lt left right
  refine ⟨q,hq,?_⟩
  rcases eq_or_lt_of_le lo with he | hl
  · have eq := ab.shared_frontier bc bf (marker q hq) (bf ▸ he.symm)
    exact Or.inl ((eq.trans bf) ▸ left_mem_segment ℝ _ _)
  rcases eq_or_lt_of_le hi with he | hr
  · have eq := cd.shared_frontier de df (marker q hq) he
    exact Or.inr (eq ▸ right_mem_segment ℝ _ _)
  rcases lt_trichotomy q.1 bc.b.1 with h | h | h
  · exact Or.inl (bc.mem_of_inside_span (marker q hq) ⟨hl,h⟩)
  · have eq := bc.shared_frontier cd cf (marker q hq) h
    exact Or.inl (eq ▸ right_mem_segment ℝ _ _)
  · exact Or.inr (cd.mem_of_inside_span (marker q hq) ⟨cf ▸ h,hr⟩)

end DCH.MarkerGap
