module

public import DCH.Perturb.Serial
public import DCH.Perturb.Incidence
public import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Tactic

/-! Online serial perturbation for the general-position conditions of §4.
The same tags serve every prefix and every subset. Sufficiently small
positive specializations may depend on the finite trace. -/

@[expose] public section
noncomputable section
namespace DCH.Perturb
open Set Filter MvPolynomial
open scoped Topology Polynomial Classical

private theorem coeffDegree (u : Pair) :
    (coeffA u).totalDegree ≤ 1 ∧ (coeffB u).totalDegree = 0 ∧ (coeffC u).totalDegree ≤ 1 := by
  refine ⟨(totalDegree_sub ..).trans ?_,totalDegree_C _,(totalDegree_sub ..).trans ?_⟩
  · simp
  · apply max_le
    all_goals exact (totalDegree_mul ..).trans (by simp)

private theorem orientationDegree (u : Triple) : (orient u).totalDegree ≤ 1 := by
  have h := coeffDegree (u.1,u.2.1)
  apply (totalDegree_add ..).trans
  apply max_le _ h.2.2
  apply (totalDegree_add ..).trans
  apply max_le <;> apply (totalDegree_mul ..).trans <;> simp_all

private theorem detDegree (u v w : Pair) : (detLines u v w).totalDegree ≤ 2 := by
  have hu := coeffDegree u
  have hv := coeffDegree v
  have hw := coeffDegree w
  have product {p q : MvPolynomial Point ℝ} {i j : ℕ}
      (hp : p.totalDegree ≤ i) (hq : q.totalDegree ≤ j) : (p*q).totalDegree ≤ i+j :=
    (totalDegree_mul ..).trans (Nat.add_le_add hp hq)
  have diff {p q : MvPolynomial Point ℝ} {d} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
      (p-q).totalDegree ≤ d := (totalDegree_sub ..).trans (max_le hp hq)
  have one {p q : MvPolynomial Point ℝ} (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) :
      (p*q).totalDegree ≤ 2 := product hp hq
  have zeroL {p q : MvPolynomial Point ℝ} {i} (hp : p.totalDegree = 0) (hq : q.totalDegree ≤ i) :
      (p*q).totalDegree ≤ i := by simpa using product hp.le hq
  have zeroR {p q : MvPolynomial Point ℝ} {i} (hp : p.totalDegree ≤ i) (hq : q.totalDegree = 0) :
      (p*q).totalDegree ≤ i := by simpa using product hp hq.le
  exact (totalDegree_add ..).trans (max_le
    (diff (one hu.1 (diff (zeroL hv.2.1 hw.2.2) (zeroR hv.2.2 hw.2.1)))
      (zeroL hu.2.1 (diff (one hv.1 hw.2.2) (one hv.2.2 hw.1))))
    (one hu.2.2 (diff (zeroR hv.1 hw.2.1) (zeroL hv.2.1 hw.1))))

private theorem conditions_spec (S : Finset Point) {P : MvPolynomial Point ℝ}
    (h : P ∈ conditions S) : P.totalDegree < 3 ∧ (↑P.vars : Set Point) ⊆ S := by
  let A := supported ℝ (↑S : Set Point)
  have const (v : ℝ) : MvPolynomial.C v ∈ A := A.algebraMap_mem v
  have coeff {p : Pair} (hp : p ∈ S ×ˢ S) :
      coeffA p ∈ A ∧ coeffB p ∈ A ∧ coeffC p ∈ A := by
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    have xa : (X p.1 : MvPolynomial Point ℝ) ∈ A := X_mem_supported.mpr ha
    have xb : (X p.2 : MvPolynomial Point ℝ) ∈ A := X_mem_supported.mpr hb
    exact ⟨A.sub_mem xb xa,const _,A.sub_mem (A.mul_mem (const _) xa) (A.mul_mem (const _) xb)⟩
  have hh := (Finset.mem_erase.mp h).2
  rcases Finset.mem_union.mp hh with ho | hd
  · obtain ⟨⟨p,q,r⟩,ht,rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨hp,hq,hr⟩ : p ∈ S ∧ q ∈ S ∧ r ∈ S := by simpa using ht
    obtain ⟨ha,hb,hc⟩ := coeff (p := (p,q)) (Finset.mem_product.mpr ⟨hp,hq⟩)
    exact ⟨by have := orientationDegree (p,q,r); omega, mem_supported.mp
      (A.add_mem (A.add_mem (A.mul_mem ha (const _)) (A.mul_mem hb (X_mem_supported.mpr hr))) hc)⟩
  · obtain ⟨⟨u,v,w⟩,ht,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hu,hv,hw⟩ : u ∈ S ×ˢ S ∧ v ∈ S ×ˢ S ∧ w ∈ S ×ˢ S :=
      ⟨(Finset.mem_product.mp ht).1,(Finset.mem_product.mp (Finset.mem_product.mp ht).2).1,
        (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2⟩
    obtain ⟨a,b,c⟩ := coeff hu
    obtain ⟨d,e,f⟩ := coeff hv
    obtain ⟨g,i,j⟩ := coeff hw
    exact ⟨Nat.lt_succ_of_le (detDegree ..),mem_supported.mp (A.add_mem
      (A.sub_mem (A.mul_mem a (A.sub_mem (A.mul_mem e j) (A.mul_mem f i)))
        (A.mul_mem b (A.sub_mem (A.mul_mem d j) (A.mul_mem f g))))
      (A.mul_mem c (A.sub_mem (A.mul_mem d i) (A.mul_mem e g))))⟩

def serialError (tag : Point → ℕ) (p : Point) (η : ℝ) :=
  η^(serialExponent 3 (tag p) - 2)

theorem serialError_tendsto (tag : Point → ℕ) (p : Point) :
    Tendsto (serialError tag p) PositiveLimit (𝓝 0) := by
  have h : 0 < 3^(tag p) := by positivity
  have hd : serialExponent 3 (tag p) - 2 ≠ 0 := by unfold serialExponent; omega
  have hη : Tendsto (fun η : ℝ => η) PositiveLimit (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  change Tendsto (fun x : ℝ => x ^ (serialExponent 3 (tag p)-2)) PositiveLimit (𝓝 0)
  simpa only [zero_pow hd] using hη.pow (serialExponent 3 (tag p)-2)

theorem serialHeight_eval (tag : Point → ℕ) (η : ℝ) (p : Point) :
    (serialHeight 3 tag p).eval η = (lift (serialError tag) η p).2 := by
  have h : 0 < 3^(tag p) := by positivity
  have hd : 2 + (serialExponent 3 (tag p)-2) = serialExponent 3 (tag p) := by
    unfold serialExponent; omega
  simp only [serialHeight,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,lift,serialError,mul_add,← pow_add,hd]
  ring

/-- With serial tags assigned at insertion, the three-term ordinate
y + x²η² + η^(3·3^tag) realizes every required incidence inequality.
The update uses a single multiplication on the fresh-exponent counter. -/
theorem online_general_position (S : Finset Point) (tag : Point → ℕ)
    (ht : InjOn tag (↑S : Set Point)) (hx : InjOn Prod.fst (↑S : Set Point)) :
    ∀ᶠ η in PositiveLimit, ∀ T ⊆ S,
      let move := lift (serialError tag) η
      GeneralPosition (T.image move) ∧ UpperChain (T.image move) = (UpperChain T).map move := by
  have avoid : ∀ᶠ η in PositiveLimit, ∀ P ∈ conditions S,
      MvPolynomial.eval (fun p => (lift (serialError tag) η p).2) P ≠ 0 := by
    apply (eventually_all_finset _).mpr
    intro P hp
    obtain ⟨hd,hv⟩ := conditions_spec S hp
    have hpoly := serial_nonzero (Finset.mem_erase.mp hp).1 hd tag (ht.mono hv)
    have hf : PositiveLimit ≤ (cofinite : Filter ℝ) :=
      (nhdsWithin_mono 0 (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ h => ne_of_gt h)).trans (nhdsNE_le_cofinite _)
    filter_upwards [(Polynomial.eventually_eval_ne_zero_cofinite hpoly).filter_mono hf] with η h
    simpa only [eval_assignment,serialHeight_eval] using h
  filter_upwards [avoid,upperChain_lift S (serialError tag) (fun p _ => serialError_tendsto tag p)] with η h hc
  have gp := position_of_conditions S hx _ h
  exact fun T hT => ⟨gp.mono (Finset.image_subset_image hT),hc T hT⟩

end DCH.Perturb
