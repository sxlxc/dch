module

public import DCH.Lower.Chambers
public import DCH.Lower.PathVariety
public import Mathlib.Algebra.MvPolynomial.Monad

/-! Fix all separator coordinates and count the gaps reached by each accepting
path. Every chamber wall contains a coincident input and separator. -/

@[expose] public section

noncomputable section

namespace DCH.Lower

open MvPolynomial AlgebraicTree Set
abbrev GapPattern (n k : ℕ) := Fin n → Fin (k+1)

def cut (n : ℕ) {k : ℕ} (j : Fin k) := 2*(n+1:ℝ)*(2*j.val+2)

def gapChamber {n k h : ℕ} (g : GapPattern n k) : Set (PathVars (Fin n) h → ℝ) :=
  {z | ∀ (i : Fin n) (j : Fin k), if (g i).val ≤ j.val then z (.inl i) < cut n j else cut n j < z (.inl i)}

theorem gapChamber_open {n k h : ℕ} (g : GapPattern n k) : IsOpen (gapChamber (h := h) g) := by
  have he : gapChamber (h := h) g = ⋂ (i : Fin n) (j : Fin k),
      {z : PathVars (Fin n) h → ℝ | if (g i).val ≤ j.val then z (.inl i) < cut n j else cut n j < z (.inl i)} := by
    ext z; simp [gapChamber]
  rw [he]
  refine isOpen_iInter_of_finite (fun i => isOpen_iInter_of_finite fun j => ?_)
  by_cases hh : (g i).val ≤ j.val
  · simpa [hh] using (isOpen_lt (continuous_apply (Sum.inl i : PathVars (Fin n) h)) (continuous_const (y := cut n j)))
  · simpa [hh] using (isOpen_lt (continuous_const (y := cut n j)) (continuous_apply (Sum.inl i : PathVars (Fin n) h)))

private theorem chamber_order {n k h : ℕ} {g f : GapPattern n k} {z : PathVars (Fin n) h → ℝ}
    (hg : z ∈ gapChamber g) (hf : z ∈ gapChamber f) (i : Fin n) : g i ≤ f i := by
  by_contra! hc
  let j : Fin k := ⟨(f i).val, by have ht := (g i).isLt; change (f i).val < (g i).val at hc; omega⟩
  have h₁ := hg i j
  have h₂ := hf i j
  have hl : ¬ (g i).val ≤ j.val := Nat.not_le.mpr hc
  have hr : (f i).val ≤ j.val := le_rfl
  simp [hl,hr] at h₁ h₂
  exact h₁.asymm h₂

theorem gapChamber_disjoint (n k h : ℕ) : Pairwise (fun a b : GapPattern n k =>
    Disjoint (gapChamber (h := h) a) (gapChamber b)) := by
  intro a b hab
  exact Set.disjoint_left.mpr fun _ ha hb => hab (funext fun i =>
    le_antisymm (chamber_order ha hb i) (chamber_order hb ha i))

theorem gapChamber_wall {n k h : ℕ} (g : GapPattern n k) (z : PathVars (Fin n) h → ℝ)
    (hc : z ∈ closure (gapChamber g)) (hu : z ∉ gapChamber g) :
    ∃ (i : Fin n) (j : Fin k), z (.inl i) = cut n j := by
  change ¬ ∀ i j, _ at hu
  push Not at hu
  obtain ⟨i,j,hn⟩ := hu
  refine ⟨i,j,?_⟩
  by_cases hs : (g i).val ≤ j.val
  · have closed : IsClosed {w : PathVars (Fin n) h → ℝ | w (.inl i) ≤ cut n j} :=
      isClosed_le (continuous_apply _) continuous_const
    have hh := closure_minimal (t := {w : PathVars (Fin n) h → ℝ | w (.inl i) ≤ cut n j})
      (fun w hw => (show w (.inl i) < cut n j by simpa [hs] using hw i j).le) closed hc
    exact le_antisymm hh (by simpa [hs] using hn)
  · have closed : IsClosed {w : PathVars (Fin n) h → ℝ | cut n j ≤ w (.inl i)} :=
      isClosed_le continuous_const (continuous_apply _)
    have hh := closure_minimal (t := {w : PathVars (Fin n) h → ℝ | cut n j ≤ w (.inl i)})
      (fun w hw => (show cut n j < w (.inl i) by simpa [hs] using hw i j).le) closed hc
    exact le_antisymm (by simpa [hs] using hn) hh

theorem gapWitness_in_chamber {n k h : ℕ} (g : GapPattern n k) (w : Fin h × Bool → ℝ) :
    Sum.elim (gapWitness g).1 w ∈ gapChamber g := by
  intro i j
  by_cases hs : (g i).val ≤ j.val
  · have hg := gapWitness_left g i j hs
    change (gapWitness g).1 i + 2*(n+1:ℝ) ≤ cut n j at hg
    simp [hs]; linarith [Nat.cast_nonneg (α := ℝ) n]
  · have hg := gapWitness_right g i j (lt_of_not_ge hs)
    change cut n j + 2*(n+1:ℝ) ≤ (gapWitness g).1 i at hg
    simp [hs]; linarith [Nat.cast_nonneg (α := ℝ) n]

def specializeVar {n k h : ℕ} : PathVars (Fin n ⊕ Fin k) h → MvPolynomial (PathVars (Fin n) h) ℝ
  | .inl (.inl i) => X (.inl i)
  | .inl (.inr j) => C (cut n j)
  | .inr u => X (.inr u)

theorem bind_degree {α β : Type} (f : α → MvPolynomial β ℝ) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (p : MvPolynomial α ℝ) : (bind₁ f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [bind₁_monomial]
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C,zero_add]
  apply (totalDegree_finsetProd _ _).trans
  apply le_trans _ (le_totalDegree hm)
  apply Finset.sum_le_sum
  intro i _
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hf i))

def fixInputs {n k h : ℕ} (x : PathVars (Fin n) h → ℝ) : Fin n ⊕ Fin k → ℝ :=
  Sum.elim (x ∘ Sum.inl) (cut n)

theorem eval_specialize {n k h : ℕ} (x : PathVars (Fin n) h → ℝ) (p : MvPolynomial (PathVars (Fin n ⊕ Fin k) h) ℝ) :
    MvPolynomial.eval x (bind₁ specializeVar p) =
      MvPolynomial.eval (Sum.elim (fixInputs x) (x ∘ Sum.inr)) p := by
  change aeval x (bind₁ specializeVar p) = aeval _ p
  rw [aeval_bind₁]
  congr 2
  funext i
  rcases i with (i|j) | w <;> simp [specializeVar,fixInputs]

theorem gap_power_bound {n k h : ℕ} (W : Set (Input n k))
    (hW : W ⊆ DisjointInput n k) (hw : ∀ g, gapWitness g ∈ W)
    (t : AlgebraicTree (Fin n ⊕ Fin k))
    (ht : t.DecidesWithin ((inputHomeomorph n k) ⁻¹' W) h) :
    (k+1)^n ≤ 2^h * 5^(n+2*h) := by
  classical
  have paths (z : Fin n ⊕ Fin k → ℝ) :
      inputHomeomorph n k z ∈ W ↔ ∃ b, z ∈ pathRegion h t b := by
    obtain ⟨v,c,hr,hc,hv⟩ := ht z
    rw [mem_pathRegion_iff_run]
    constructor
    · intro hz
      exact ⟨c,hc,hv.mpr hz ▸ hr⟩
    · rintro ⟨c',_,he⟩
      rw [hr] at he
      exact hv.mp (Prod.mk.inj (Option.some.inj he)).1
  let z (g : GapPattern n k) := Sum.elim (gapWitness g).1 (cut n : Fin k → ℝ)
  have hg (g : GapPattern n k) : ∃ b, z g ∈ pathRegion h t b := (paths _).mp (hw g)
  choose select hselect using hg
  have hlift (g : GapPattern n k) := (pathSystem_correct id h t (select g) (z g)).mp (hselect g)
  choose w hwit using hlift
  have hfiber (b : Fin h → Bool) :
      Fintype.card {g : GapPattern n k // select g = b} ≤ 5^(n+2*h) := by
    let J := {g : GapPattern n k // select g = b}
    let L := pathSystem id h t b
    let P := L.map (bind₁ specializeVar)
    have hdeg : ∀ p ∈ P, p.totalDegree ≤ 2 := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      apply (bind_degree _ _ q).trans (pathSystem_degree id h t b q hq)
      rintro ((i|j)|v) <;> simp [specializeVar]
    have he (y : PathVars (Fin n) h → ℝ) :
        (∀ p ∈ P, MvPolynomial.eval y p = 0) ↔
          ∀ p ∈ L, MvPolynomial.eval (Sum.elim (fixInputs y) (y ∘ Sum.inr)) p = 0 := by
      simp [P,eval_specialize]
    let x (j : J) := Sum.elim (gapWitness j.val).1 (w j.val)
    have hz (j : J) : ∀ p ∈ P, MvPolynomial.eval (x j) p = 0 := by
      apply (he _).mpr
      have hj := hwit j.val
      rw [j.property] at hj
      exact hj
    have hall := PowerSystem.chamber_count P hdeg (fun j : J => gapChamber (h := h) j.val)
      (fun j => gapChamber_open j.val)
      (fun _ _ hne => gapChamber_disjoint n k h (fun he => hne (Subtype.ext he)))
      x (fun j => gapWitness_in_chamber j.val _) hz (by
        intro j y hc hu
        by_contra! hzero
        have hpath := (pathSystem_correct id h t b (fixInputs y)).mpr ⟨y ∘ Sum.inr,(he y).mp hzero⟩
        have hy := hW ((paths _).mpr ⟨b,hpath⟩)
        obtain ⟨i,l,hil⟩ := gapChamber_wall j.val y hc hu
        exact hy.2 i l hil)
    simpa [J,PathVars,Nat.mul_comm] using hall
  have hsum := Fintype.card_congr (Equiv.sigmaFiberEquiv select)
  rw [Fintype.card_sigma] at hsum
  have hle := Finset.sum_le_sum (s := Finset.univ) (fun b _ => hfiber b)
  rw [hsum] at hle
  simpa [GapPattern] using hle

/-- The fixed separators eliminate all k separator coordinates from the
polynomial-system dimension. The resulting base-five bound implies the
paper's denominator 57 even at k = 10. -/
theorem height_of_gap_witnesses {n k h : ℕ} (hk : 10 ≤ k) (W : Set (Input n k))
    (hW : W ⊆ DisjointInput n k) (hw : ∀ g, gapWitness g ∈ W)
    (t : AlgebraicTree (Fin n ⊕ Fin k))
    (ht : t.DecidesWithin ((inputHomeomorph n k) ⁻¹' W) h) :
    n * Real.logb 2 k / 57 ≤ h := by
  have hb := gap_power_bound W hW hw t ht
  have hbR : ((k:ℝ)+1)^n ≤ 2^h * 5^(n+2*h) := by exact_mod_cast hb
  have htwo : (1:ℝ) < 2 := by norm_num
  have hl := Real.logb_le_logb_of_le (b := 2) htwo (by positivity) hbR
  rw [Real.logb_mul (by positivity) (by positivity)] at hl
  simp only [Real.logb_pow, Real.logb_self_eq_one htwo, mul_one, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat] at hl
  have h₅ := Real.logb_le_logb_of_le (b := 2) htwo (by positivity)
    (show (5:ℝ)^3 ≤ 2^7 by norm_num)
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one htwo] at h₅
  have hkR : (10:ℝ) ≤ k := by exact_mod_cast hk
  have h₃ := Real.logb_le_logb_of_le (b := 2) htwo (by positivity)
    (show (2:ℝ)^3 ≤ k by norm_num; linarith)
  rw [Real.logb_pow,Real.logb_self_eq_one htwo] at h₃
  norm_num only [Nat.cast_ofNat,mul_one] at h₅ h₃
  have hsucc := Real.logb_le_logb_of_le htwo (by linarith : 0 < (k:ℝ))
    (by linarith : (k:ℝ) ≤ k+1)
  have hlog : 0 ≤ 154 * Real.logb 2 k - 171 * Real.logb 2 5 := by linarith
  nlinarith [mul_nonneg (Nat.cast_nonneg n (α := ℝ)) hlog,
    mul_nonneg (Nat.cast_nonneg n (α := ℝ)) (sub_nonneg.mpr hsucc),
    mul_nonneg (Nat.cast_nonneg h (α := ℝ)) (show 0 ≤ 7 - 3*Real.logb 2 5 by linarith)]

/-- Lemma 28 for disjointness, allowing repeated X inputs. -/
theorem disjoint_height {n k h : ℕ} (hk : 10 ≤ k) (t : AlgebraicTree (Fin n ⊕ Fin k))
    (ht : t.DecidesWithin ((inputHomeomorph n k) ⁻¹' DisjointInput n k) h) :
    n * Real.logb 2 k / 57 ≤ h :=
  height_of_gap_witnesses hk _ Subset.rfl (fun g => freshInput_subset_disjoint _ _ (gapWitness_mem_fresh g)) t ht

end DCH.Lower
