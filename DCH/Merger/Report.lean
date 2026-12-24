module

public import DCH.Merger.Interface
import Mathlib.Tactic

/-! # Shrinking replacements and the ordered output of a merger -/

@[expose] public section

namespace DCH.Merger

open Set

theorem upperVertex_persists {S T : Finset Point} {p : Point} (hs : upperClosure T ⊆ upperClosure S)
    (hv : p ∈ upperVertices S) (hp : p ∈ T) : p ∈ upperVertices T :=
  inter_extremePoints_subset_extremePoints_of_subset hs ⟨subset_upperClosure _ hp,hv⟩

/-- Union preserves shrinking, even if newly inserted inputs are not themselves
members of the old point set. -/
theorem upperClosure_union_mono {A B A' B' : Finset Point}
    (hA : upperClosure A' ⊆ upperClosure A) (hB : upperClosure B' ⊆ upperClosure B) :
    upperClosure (A' ∪ B' : Finset Point) ⊆ upperClosure (A ∪ B : Finset Point) := by
  apply upperClosure_min
  intro p hp
  rcases Finset.mem_union.mp hp with ha | hb
  · exact upperClosure_mono (show (↑A : Set Point) ⊆ ↑(A ∪ B : Finset Point) from Finset.subset_union_left)
      (hA (subset_upperClosure _ ha))
  · exact upperClosure_mono (show (↑B : Set Point) ⊆ ↑(A ∪ B : Finset Point) from Finset.subset_union_right)
      (hB (subset_upperClosure _ hb))

theorem LegalReplace.union_shrinks {I : Inputs} {d : Bool} {p : Point} {L : List Point}
    (h : LegalReplace I d p L) : upperClosure (I.replace d p L).points ⊆ upperClosure I.points := by
  have hs := h.shrinking
  cases d
  · exact upperClosure_union_mono hs Subset.rfl
  · exact upperClosure_union_mono Subset.rfl hs

theorem mem_splice_of_ne {A L : List Point} {p q : Point} (hq : q ∈ A) (hn : q ≠ p) :
    q ∈ splice p L A := by
  induction A with
  | nil => simp at hq
  | cons a A ih =>
    by_cases ha : a = p
    · simp only [splice,ha,↓reduceIte,List.mem_append]
      exact .inr ((List.mem_cons.mp hq).resolve_left (fun he => hn (he.trans ha)))
    · simp only [splice,ha,↓reduceIte,List.mem_cons] at *
      exact hq.imp_right ih

theorem retains_input {I : Inputs} {d : Bool} {p q : Point} {L : List Point}
    (hq : q ∈ I.points) (hn : q ≠ p) : q ∈ (I.replace d p L).points := by
  cases d <;> simp only [Inputs.points,Inputs.replace,Inputs.write,Inputs.side,↓reduceIte,
    Bool.false_eq_true,Finset.mem_union,List.mem_toFinset] at *
  · exact hq.imp_left fun h => mem_splice_of_ne h hn
  · exact hq.imp_right fun h => mem_splice_of_ne h hn

theorem LegalReplace.survivors {I : Inputs} {d : Bool} {p q : Point} {L : List Point}
    (h : LegalReplace I d p L) (hq : q ∈ I.visible) (hn : q ≠ p) :
    q ∈ (I.replace d p L).visible := by
  apply mem_upperChain.mpr
  have hv := mem_upperChain.mp hq
  exact upperVertex_persists h.union_shrinks hv (retains_input (upperVertices_subset _ hv) hn)

/-- If the removed coordinate remains an input, every old point remains
and the shrinking union has exactly its previous upper closure. In particular
deletion on one side of a shared equality stretch produces an empty report. -/
theorem LegalReplace.retained_coordinate {I : Inputs} {d : Bool} {p : Point} {L : List Point}
    (h : LegalReplace I d p L) (hp : p ∈ (I.replace d p L).points) :
    upperClosure (I.replace d p L).points = upperClosure I.points ∧
    (I.replace d p L).visible = I.visible ∧ I.report (I.replace d p L) = [] := by
  have hs : I.points ⊆ (I.replace d p L).points := by
    intro q hq
    by_cases he : q = p
    · exact he ▸ hp
    · exact retains_input hq he
  have eqcl := h.union_shrinks.antisymm (upperClosure_mono hs)
  have eqverts : upperVertices (I.replace d p L).points = upperVertices I.points :=
    congrArg (fun S : Set Point => S.extremePoints ℝ) eqcl
  have eqvis : (I.replace d p L).visible = I.visible := by
    have ev : vertexFinset (I.replace d p L).points = vertexFinset I.points := by
      ext q
      simp only [mem_vertexFinset,eqverts]
    change (vertexFinset (I.replace d p L).points).toList.mergeSort _ =
      (vertexFinset I.points).toList.mergeSort _
    rw [ev]
  refine ⟨eqcl,eqvis,?_⟩
  simp [Inputs.report,eqvis]

theorem LegalReplace.shared_report {I : Inputs} {d : Bool} {p : Point} {L : List Point}
    (h : LegalReplace I d p L) (hp : p ∈ I.side (!d)) : I.report (I.replace d p L) = [] := by
  apply (h.retained_coordinate ?_).2.2
  cases d
  · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hp)
  · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hp)

/-- A surviving consecutive old edge remains consecutive after a shrinking
replacement. Every strict new vertex in its horizontal span would have to
lie strictly above its chord, which is still an old supporting line. -/
theorem adjacent_persists {S T : Finset Point} {l r : Point}
    (h : Adjacent (upperVertices S) l r) (hs : upperClosure T ⊆ upperClosure S)
    (hl : l ∈ T) (hr : r ∈ T) : Adjacent (upperVertices T) l r := by
  refine ⟨upperVertex_persists hs h.1 hl,upperVertex_persists hs h.2.1 hr,h.2.2.1,?_⟩
  intro q hq hlq
  by_contra! hqr
  have ht := upperVertex_slopes hq hl hr hlq hqr
  have hn := upperEdge_support h q (hs hq.1)
  unfold edgeHeight edgeSlope at *
  rw [div_lt_div_iff₀ (sub_pos.mpr hqr) (sub_pos.mpr hlq)] at ht
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ (sub_pos.mpr h.2.2.1)] at hn
  linarith

theorem splice_singleton (p : Point) (L : List Point) : splice p L [p] = L := by simp [splice]

theorem LegalReplace.singleton_retains_column {I : Inputs} {d : Bool} {p : Point} {L : List Point}
    (h : LegalReplace I d p L) (hs : I.side d = [p]) :
    L.length ≤ 1 ∧ ∀ q ∈ L, q.1 = p.1 ∧ q.2 ≤ p.2 := by
  have he : (I.replace d p L).side d = L := by cases d <;> simpa [Inputs.replace,Inputs.write,
    Inputs.side] using ((congrArg (splice p L) hs).trans (splice_singleton p L))
  have hcl := h.shrinking
  rw [he,hs] at hcl
  have hcolumn (q : Point) (hq : q ∈ L) : q.1 = p.1 ∧ q.2 ≤ p.2 := by
    have hx := hcl (subset_upperClosure _ (List.mem_toFinset.mpr hq))
    simpa using hx
  have hchain := h.result
  have hsort : L.Pairwise (fun a b => a.1 < b.1) := by
    rw [← he]
    cases d with
    | false => change List.Pairwise _ (I.replace false p L).left; rw [hchain.1]; exact upperChain_increasing _
    | true => change List.Pairwise _ (I.replace true p L).right; rw [hchain.2]; exact upperChain_increasing _
  refine ⟨?_,hcolumn⟩
  cases L with
  | nil => simp
  | cons q xs =>
    cases xs with
    | nil => simp
    | cons r ys =>
      have hr := (List.pairwise_cons.mp hsort).1 r (by simp)
      exact (hr.ne ((hcolumn q (by simp)).1.trans (hcolumn r (by simp)).1.symm)).elim

end DCH.Merger
