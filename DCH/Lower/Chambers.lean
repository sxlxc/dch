module

public import DCH.Lower.Critical

/-! Count disjoint open chambers entered by a finite family of quadrics. The
quadrics may share positive-dimensional components. Only separation across
the boundaries of the chosen chambers is required. -/

@[expose] public section

noncomputable section

namespace DCH.Lower.PowerSystem

open MvPolynomial Set Filter

variable {ι J : Type} [Fintype ι] [Fintype J]

/-- A single small positive perturbation works for all witnessed chambers.
Its local minima are separated by chamber membership. -/
theorem chamber_minima (p : MvPolynomial ι ℝ) (hn : ∀ x : ι → ℝ, 0 ≤ MvPolynomial.eval x p)
    (U : J → Set (ι → ℝ)) (ho : ∀ j, IsOpen (U j)) (x : J → ι → ℝ)
    (hx : ∀ j, x j ∈ U j) (hz : ∀ j, MvPolynomial.eval (x j) p = 0)
    (hwall : ∀ j y, y ∈ closure (U j) → y ∉ U j → 0 < MvPolynomial.eval y p) :
    ∃ ε > 0, ∃ v : J → ι → ℝ, ∀ j, v j ∈ U j ∧ IsLocalMin (objective p ε) (v j) := by
  classical
  obtain ⟨M,hM⟩ := Finite.exists_le (fun j => penalty (x j))
  let R := |M|+2
  have hR : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg M]
  have hM' : M < R^6 := by
    have := pow_le_pow_right₀ hR (show 1 ≤ 6 by decide)
    dsimp [R] at *; simp only [pow_one] at this
    linarith [le_abs_self M]
  let box : Set (ι → ℝ) := Set.Icc (fun _ => -R) (fun _ => R)
  have hbox : IsCompact box := isCompact_Icc
  have low {y : ι → ℝ} (hp : penalty y < R^6) (i : ι) : |y i| < R := by
    have h := (coordinate_le_penalty y i).trans_lt hp
    by_contra! hh
    have hc := pow_le_pow_left₀ (by linarith : 0 ≤ R) hh 6
    rw [← abs_pow, abs_of_nonneg (by positivity)] at hc
    linarith
  have own (j : J) : x j ∈ box := by
    have ha := low ((hM j).trans_lt hM')
    exact ⟨fun i => (abs_lt.mp (ha i)).1.le,fun i => (abs_lt.mp (ha i)).2.le⟩
  let walls := ⋃ j, (closure (U j) \ U j) ∩ box
  have hcompact : IsCompact walls := isCompact_iUnion (fun j =>
    hbox.inter_left (isClosed_closure.sdiff (ho j)))
  have hpositive : ∀ y ∈ walls, 0 < MvPolynomial.eval y p := by
    intro y hy
    obtain ⟨j,hyj⟩ := Set.mem_iUnion.mp hy
    exact hwall j y hyj.1.1 hyj.1.2
  have hmarg : ∃ δ > 0, ∀ y ∈ walls, δ ≤ MvPolynomial.eval y p := by
    rcases walls.eq_empty_or_nonempty with hem | he
    · exact ⟨1,one_pos,by simp [hem]⟩
    · obtain ⟨z,hz,hm⟩ := hcompact.exists_isMinOn he p.continuous_eval.continuousOn
      exact ⟨_,hpositive z hz,isMinOn_iff.mp hm⟩
  obtain ⟨δ,hδ,hbd⟩ := hmarg
  let ε := δ/R
  have hε : 0 < ε := div_pos hδ (by linarith)
  have hsmall (j : J) : ε*penalty (x j) < δ := by
    have hrj : penalty (x j) < R := (hM j).trans_lt (by dsimp [R]; linarith [le_abs_self M])
    have hp := mul_lt_mul_of_pos_left hrj hε
    simpa [ε,ne_of_gt (show 0 < R by linarith)] using hp
  have cont : Continuous (objective p ε) :=
    p.continuous_eval.add (continuous_const.mul (continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 6)))
  have heach (j : J) : ∃ y ∈ U j, IsLocalMin (objective p ε) y := by
    let T := closure (U j) ∩ box
    have hj : x j ∈ T := ⟨subset_closure (hx j),own j⟩
    obtain ⟨y,hy,hmin⟩ := (hbox.inter_left isClosed_closure).exists_isMinOn
      (show T.Nonempty from ⟨x j,hj⟩) cont.continuousOn
    have hval := isMinOn_iff.mp hmin (x j) hj
    simp only [objective, hz,zero_add] at hval
    have hyv : penalty y ≤ penalty (x j) := by
      by_contra! h
      linarith [mul_lt_mul_of_pos_left h hε,hn y]
    have hyI : y ∈ U j := by
      by_contra hh
      have hw := hbd y (Set.mem_iUnion.mpr ⟨j,⟨hy.1,hh⟩,hy.2⟩)
      linarith [hsmall j,mul_nonneg hε.le (penalty_nonneg y)]
    have bnd := low (hyv.trans_lt ((hM j).trans_lt hM'))
    have hnbox : box ∈ nhds y := by
      have hne : ∀ᶠ z in nhds y, ∀ i, -R < z i ∧ z i < R := by
        apply eventually_all.mpr
        intro i
        exact ((continuous_apply i).continuousAt.preimage_mem_nhds
          (Ioo_mem_nhds (abs_lt.mp (bnd i)).1 (abs_lt.mp (bnd i)).2))
      exact hne.mono fun z h => ⟨fun i => (h i).1.le,fun i => (h i).2.le⟩
    refine ⟨y,hyI,hmin.isLocalMin ?_⟩
    exact Filter.inter_mem (Filter.mem_of_superset ((ho j).mem_nhds hyI) subset_closure) hnbox
  choose v hv hlocal using heach
  exact ⟨ε,hε,v,fun j => ⟨hv j,hlocal j⟩⟩

/-- A family of disjoint chambers containing zeros and having zero-free
boundaries has cardinality at most 5^d in d variables. -/
theorem chamber_count (P : List (MvPolynomial ι ℝ)) (hp : ∀ p ∈ P, p.totalDegree ≤ 2)
    (U : J → Set (ι → ℝ)) (ho : ∀ j, IsOpen (U j)) (hd : Pairwise (fun a b => Disjoint (U a) (U b)))
    (x : J → ι → ℝ) (hx : ∀ j, x j ∈ U j)
    (hz : ∀ j p, p ∈ P → MvPolynomial.eval (x j) p = 0)
    (hwall : ∀ j y, y ∈ closure (U j) → y ∉ U j → ∃ p ∈ P, MvPolynomial.eval y p ≠ 0) :
    Fintype.card J ≤ 5^Fintype.card ι := by
  obtain ⟨ε,hε,v,hv⟩ := chamber_minima (squares P) (fun y => (eval_squares P y).1) U ho x hx
    (fun j => (eval_squares P _).2.mpr (hz j)) (by
      intro j y hc hu
      obtain ⟨p,hp,hn⟩ := hwall j y hc hu
      exact lt_of_le_of_ne (eval_squares P y).1
        (fun h => hn ((eval_squares P y).2.mp h.symm p hp)))
  apply card_le (criticalPoly (squares P) ε) (critical_degree _ _ (squares_degree P hp)) v
  · intro a b he
    by_contra! hab
    exact Set.disjoint_left.mp (hd hab) (hv a).1 (he ▸ (hv b).1)
  · exact fun j i => localMin_critical _ hε (hv j).2 i

end DCH.Lower.PowerSystem
