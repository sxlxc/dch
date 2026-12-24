module

public import DCH.Lower.Tree
public import DCH.Lower.Height
public import Mathlib.Topology.Homeomorph.Lemmas

/-! The decomposition into at most 2^h accepting path regions in Ben-Or's
Theorem 3. The real-algebraic bound on the components of each region is a
separate obligation. -/

@[expose] public section

namespace DCH.AlgebraicTree

/-- The set of inputs accepted by following prescribed branch choices for at
most fuel vertices. Bits at arithmetic vertices and leaves are unused. -/
def pathRegion {ι : Type} : (fuel : ℕ) → AlgebraicTree ι → (Fin fuel → Bool) → Set (ι → ℝ)
  | 0, _, _ => ∅
  | _+1, .leaf b, _ => fun _ => b = true
  | fuel+1, .compute op next, bits => { x |
    ∃ v, op.eval x = some v ∧ extend x v ∈ pathRegion fuel next (bits ∘ Fin.succ) }
  | fuel+1, .branch test i yes no, bits => { x |
    test.eval (x i) = bits 0 ∧ x ∈ pathRegion fuel (if bits 0 then yes else no) (bits ∘ Fin.succ) }

theorem mem_pathRegion_iff_run {ι : Type} (fuel : ℕ) (t : AlgebraicTree ι) (x : ι → ℝ) :
    (∃ bits, x ∈ pathRegion fuel t bits) ↔ ∃ c ≤ fuel, t.run x = some (true,c) := by
  induction fuel generalizing ι with
  | zero =>
    simp only [pathRegion, Set.notMem_empty, exists_const, Nat.le_zero,
      false_iff]
    cases t with
    | leaf b => simp [run]
    | compute op next =>
      cases hv : op.eval x with
      | none => simp [run,hv]
      | some v =>
        cases hr : next.run (extend x v) with
        | none => simp [run,hv,hr]
        | some res => simp [run,hv,hr]
    | branch p i l r =>
      cases ht : p.eval (x i) <;> simp only [run, ht, Bool.false_eq_true, ite_false, ite_true]
      · cases hr : r.run x <;> simp
      · cases hr : l.run x <;> simp
  | succ fuel ih =>
    cases t with
    | leaf b =>
      simp [pathRegion, run]; rfl
    | compute op next =>
      cases hv : op.eval x with
      | none => simp [pathRegion, run, hv]
      | some v =>
        have hpath : (∃ bits : Fin (fuel+1) → Bool,
            extend x v ∈ pathRegion fuel next (bits ∘ Fin.succ)) ↔
            ∃ bits, extend x v ∈ pathRegion fuel next bits := by
          exact ⟨fun ⟨w,hw⟩ => ⟨_,hw⟩, fun ⟨w,hw⟩ => ⟨Fin.cons false w, by simpa using hw⟩⟩
        have he : (∃ bits, x ∈ pathRegion (fuel+1) (.compute op next) bits) ↔
            ∃ bits : Fin (fuel+1) → Bool, extend x v ∈ pathRegion fuel next (bits ∘ Fin.succ) := by
          simp [pathRegion, hv]
        rw [he, hpath, ih]
        cases hr : next.run (extend x v) with
        | none => simp [run,hv,hr]
        | some res =>
          rcases res with ⟨b,c⟩
          simp [run,hv,hr]
    | branch test i yes no =>
      let hbit := test.eval (x i)
      let next := if hbit then yes else no
      have hpath : (∃ bits, x ∈ pathRegion (fuel+1) (.branch test i yes no) bits) ↔
          ∃ bits, x ∈ pathRegion fuel next bits := by
        constructor
        · rintro ⟨w,hw,hc⟩
          exact ⟨w ∘ Fin.succ, by simpa [next,hbit,hw] using hc⟩
        · rintro ⟨w,hw⟩
          exact ⟨Fin.cons hbit w, by simp [pathRegion,next,hbit] at hw ⊢; exact hw⟩
      rw [hpath, ih]
      change _ ↔ ∃ c ≤ fuel+1, Option.bind (if hbit then yes.run x else no.run x)
        (fun r => some (r.1,r.2+1)) = some (true,c)
      cases hb : hbit <;> simp only [next,hb,Bool.false_eq_true,ite_false,ite_true]
      · cases hr : no.run x with
        | none => simp
        | some res => rcases res with ⟨b,c⟩; simp
      · cases hr : yes.run x with
        | none => simp
        | some res => rcases res with ⟨b,c⟩; simp

end DCH.AlgebraicTree

namespace DCH.Lower

/-- Any finite cover bounds the number of components by the sum of uniform
component bounds on its pieces, without needing the pieces to be closed. -/
theorem component_count_of_cover {X ι : Type} [TopologicalSpace X] [Fintype ι]
    (W : Set X) (U : ι → Set X) (bound : ℕ)
    (hsub : ∀ i, U i ⊆ W) (hcover : ∀ x ∈ W, ∃ i, x ∈ U i)
    (hU : ∀ i, ENat.card (ConnectedComponents (U i)) ≤ bound) :
    ENat.card (ConnectedComponents W) ≤ Fintype.card ι * (bound : ℕ∞) := by
  classical
  let incl (i : ι) : U i → W := fun x => ⟨x.val, hsub i x.property⟩
  have hc (i : ι) : Continuous (incl i) := continuous_subtype_val.subtype_mk _
  let map : (Σ i, ConnectedComponents (U i)) → ConnectedComponents W :=
    fun z => (hc z.1).connectedComponentsMap z.2
  have hsurj : Function.Surjective map := by
    intro q
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe q
    obtain ⟨i,hi⟩ := hcover x x.property
    exact ⟨⟨i, ConnectedComponents.mk ⟨x.val,hi⟩⟩,rfl⟩
  obtain ⟨inv,hinv⟩ := hsurj.hasRightInverse
  have (i : ι) : Finite (ConnectedComponents (U i)) :=
    ENat.card_lt_top.mp ((hU i).trans_lt (ENat.natCast_lt_top _))
  let (i : ι) := Fintype.ofFinite (ConnectedComponents (U i))
  have hnat (i : ι) : Fintype.card (ConnectedComponents (U i)) ≤ bound := by
    simpa using hU i
  refine (ENat.card_le_card_of_injective hinv.injective).trans ?_
  simp only [ENat.card_eq_coe_fintype_card, Fintype.card_sigma]
  exact_mod_cast (calc
    ∑ i, Fintype.card (ConnectedComponents (U i)) ≤ ∑ _ : ι, bound := Finset.sum_le_sum (fun i _ => hnat i)
    _ = _ := by simp)

/-- Component bound for accepting paths with a uniform finite bound K. -/
theorem component_bound_of_path_cap {ι : Type} (t : AlgebraicTree ι)
    {W : Set (ι → ℝ)} {h K : ℕ} (ht : t.DecidesWithin W h)
    (hpaths : ∀ bits, ENat.card (ConnectedComponents (t.pathRegion h bits)) ≤ K) :
    ENat.card (ConnectedComponents W) ≤ 2^h * (K:ℕ∞) := by
  have hm (x : ι → ℝ) : x ∈ W ↔ ∃ bits, x ∈ t.pathRegion h bits := by
    obtain ⟨b,c,hr,hc,hb⟩ := ht x
    rw [AlgebraicTree.mem_pathRegion_iff_run]
    constructor
    · intro hx; exact ⟨c, hc, hb.mpr hx ▸ hr⟩
    · rintro ⟨c',_,hr'⟩
      rw [hr] at hr'
      exact hb.mp ((Prod.mk.inj (Option.some.inj hr')).1)
  simpa using component_count_of_cover W (t.pathRegion h) K
    (fun i x hx => (hm x).2 ⟨i,hx⟩) (fun x hx => (hm x).1 hx) hpaths

theorem component_bound_of_path_regions {ι : Type} [Fintype ι] (t : AlgebraicTree ι)
    {W : Set (ι → ℝ)} {h : ℕ} (ht : t.DecidesWithin W h)
    (hpaths : ∀ bits, ENat.card (ConnectedComponents (t.pathRegion h bits)) ≤
      (3:ℕ)^(Fintype.card ι+h)) :
    ENat.card (ConnectedComponents W) ≤ 2^h * (3:ℕ∞)^(Fintype.card ι+h) := by
  simpa using component_bound_of_path_cap t ht (K := 3^(Fintype.card ι+h)) (by simpa using hpaths)

/-- Relate the paired coordinate presentation in Definition 27 to a single
input register family. Restriction to the accepted inputs is a homeomorphism. -/
def inputHomeomorph (n k : ℕ) :
    ((Fin n ⊕ Fin k) → ℝ) ≃ₜ Input n k := Homeomorph.sumArrowHomeomorphProdArrow

/-- The implication from a uniform per-path component bound to the exact
depth conclusion in Lemma 28, for both the original and the fresh reductions. -/
theorem height_of_path_regions {n k h : ℕ} (hk : 10 ≤ k) (hkn : k ≤ n)
    (W : Set (Input n k)) (hcount : (k+1 : ℕ∞)^n ≤ ENat.card (ConnectedComponents W))
    (t : AlgebraicTree (Fin n ⊕ Fin k))
    (ht : t.DecidesWithin ((inputHomeomorph n k) ⁻¹' W) h)
    (hpaths : ∀ bits, ENat.card (ConnectedComponents (t.pathRegion h bits)) ≤
      (3:ℕ)^(n+k+h)) : n * Real.logb 2 k / 57 ≤ h := by
  apply height_of_component_bounds hk hkn hcount
  let e : ((inputHomeomorph n k) ⁻¹' W) ≃ₜ W :=
    (inputHomeomorph n k).subtype (fun _ => Iff.rfl)
  obtain ⟨inv,hinv⟩ := (e.continuous.connectedComponentsMap_surjective e.surjective).hasRightInverse
  refine (ENat.card_le_card_of_injective hinv.injective).trans ?_
  simpa using component_bound_of_path_regions t ht (by simpa using hpaths)

end DCH.Lower
