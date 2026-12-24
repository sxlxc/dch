module

public import DCH.Lower.PathLift

/-! A whole accepting path as a coordinate projection of simultaneous quadratic
equations. The witness count here is two per visited vertex. -/

@[expose] public section

noncomputable section

namespace DCH.AlgebraicTree

open MvPolynomial DCH.Lower.PolynomialRegion

/-- Two free witness coordinates for every path step, supplied in reverse
chronological order alongside the input variables. -/
abbrev PathVars (ι : Type) (h : ℕ) := ι ⊕ (Fin h × Bool)

def oldVar {ι : Type} {h : ℕ} : PathVars ι h → PathVars ι (h+1)
  | .inl i => .inl i
  | .inr (n,b) => .inr (n.succ,b)

def computeVar {ι σ : Type} {h : ℕ} (v : ι → σ) : PathVars (Option ι) h → PathVars σ (h+1)
  | .inl none => .inr (0,false)
  | .inl (some i) => .inl (v i)
  | .inr (n,b) => .inr (n.succ,b)

def extendWitness {h : ℕ} (out aux : ℝ) (tail : Fin h × Bool → ℝ) : Fin (h+1) × Bool → ℝ :=
  fun ⟨i,b⟩ => Fin.cases (if b then aux else out) (fun j => tail (j,b)) i

def tailWitness {h : ℕ} (w : Fin (h+1) × Bool → ℝ) (a : Fin h × Bool) : ℝ :=
  w (a.1.succ, a.2)

@[simp] theorem with_oldVar {ι : Type} {h : ℕ} (x : ι → ℝ) (w : Fin (h+1) × Bool → ℝ) :
    Sum.elim x w ∘ oldVar = Sum.elim x (tailWitness w) := by
  funext i; rcases i with i | ⟨j,b⟩ <;> rfl

@[simp] theorem with_computeVar {ι σ : Type} {h : ℕ} (v : ι → σ) (x : σ → ℝ) (w : Fin (h+1) × Bool → ℝ) :
    Sum.elim x w ∘ computeVar v = Sum.elim (extend (x ∘ v) (w (0,false))) (tailWitness w) := by
  funext i; rcases i with _|⟨j,b⟩
  · rename_i o; cases o <;> rfl
  · rfl

@[simp] theorem tail_extend {h : ℕ} (out aux : ℝ) (w : Fin h × Bool → ℝ) :
    tailWitness (extendWitness out aux w) = w := rfl

def pathSystem {ι σ : Type} (v : ι → σ) : (h : ℕ) → AlgebraicTree ι →
    (Fin h → Bool) → List (MvPolynomial (PathVars σ h) ℝ)
  | 0, _, _ => [1]
  | _+1, .leaf answer, _ => if answer then [] else [1]
  | h+1, .compute op next, bits =>
    op.graphEquations (Sum.inl ∘ v) (.inr (0,false)) (.inr (0,true)) ++
    (pathSystem id h next (bits ∘ Fin.succ)).map (MvPolynomial.rename (computeVar v))
  | h+1, .branch test i yes no, bits =>
    (test.constraint (bits 0)).equations (.inl (v i)) (.inr (0,false)) (.inr (0,true)) ++
    (pathSystem v h (if bits 0 then yes else no) (bits ∘ Fin.succ)).map
      (MvPolynomial.rename oldVar)

@[simp] theorem eval_all_rename {ι σ : Type} (v : ι → σ) (z : σ → ℝ) (L : List (MvPolynomial ι ℝ)) :
    (∀ p ∈ L.map (MvPolynomial.rename v), MvPolynomial.eval z p = 0) ↔
      ∀ p ∈ L, MvPolynomial.eval (z ∘ v) p = 0 := by
  simp [MvPolynomial.eval_rename]

theorem pathSystem_degree {ι σ : Type} (v : ι → σ) (h : ℕ) (t : AlgebraicTree ι)
    (b : Fin h → Bool) : ∀ p ∈ pathSystem v h t b, p.totalDegree ≤ 2 := by
  induction h generalizing ι σ with
  | zero => simp [pathSystem]
  | succ h ih =>
    cases t with
    | leaf answer => cases answer <;> simp [pathSystem]
    | compute op t =>
      rw [pathSystem, List.forall_mem_append]
      refine ⟨op.graph_degree _ _ _, ?_⟩
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact (totalDegree_rename_le _ _).trans (ih id t _ _ hq)
    | branch test i l r =>
      rw [pathSystem, List.forall_mem_append]
      refine ⟨(test.constraint (b 0)).degree _ _ _, ?_⟩
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact (totalDegree_rename_le _ _).trans (ih v _ _ _ hq)

theorem pathSystem_correct {ι σ : Type} (v : ι → σ) (h : ℕ) (t : AlgebraicTree ι)
    (bits : Fin h → Bool) (x : σ → ℝ) :
    (x ∘ v) ∈ pathRegion h t bits ↔ ∃ w : Fin h × Bool → ℝ,
      ∀ p ∈ pathSystem v h t bits, MvPolynomial.eval (Sum.elim x w) p = 0 := by
  induction h generalizing ι σ with
  | zero => simp [pathRegion,pathSystem]
  | succ h ih =>
    cases t with
    | leaf answer =>
      cases answer <;> simp [pathSystem,pathRegion]
      · exact id
      · trivial
    | compute op t =>
      change (∃ r, op.eval (x ∘ v) = some r ∧ _ ) ↔ _
      constructor
      · rintro ⟨r,hr,ht⟩
        obtain ⟨w,hw⟩ := (ih id t _ (extend (x ∘ v) r)).1 ht
        let a := op.auxValue (x ∘ v) r
        let u := extendWitness r a w
        refine ⟨u,?_⟩
        rw [pathSystem, List.forall_mem_append,eval_all_rename,with_computeVar]
        exact ⟨op.graph_complete _ _ _ _ hr rfl,hw⟩
      · rintro ⟨w,hw⟩
        rw [pathSystem, List.forall_mem_append,eval_all_rename,with_computeVar] at hw
        obtain ⟨he,_⟩ := (op.graph_eval _ _ _ _).1 hw.1
        exact ⟨w (0,false),he,(ih id t _ _).2 ⟨tailWitness w,hw.2⟩⟩
    | branch test i l r =>
      change (test.eval ((x ∘ v) i) = bits 0 ∧ (x ∘ v) ∈ pathRegion _ _ _) ↔ _
      let c := test.constraint (bits 0)
      constructor
      · rintro ⟨hb,hn⟩
        obtain ⟨w,hw⟩ := (ih v _ _ _).1 hn
        let a := c.witness ((x ∘ v) i)
        let u := extendWitness a.1 a.2 w
        refine ⟨u,?_⟩
        rw [pathSystem, List.forall_mem_append,eval_all_rename,with_oldVar]
        exact ⟨c.complete _ _ _ _ ((test.constraint_iff _ _).2 hb) rfl rfl,hw⟩
      · rintro ⟨w,hw⟩
        rw [pathSystem, List.forall_mem_append,eval_all_rename,with_oldVar] at hw
        exact ⟨(test.constraint_iff _ _).1 (c.sound (Sum.elim x w) (.inl (v i)) (.inr (0,false)) (.inr (0,true)) hw.1),(ih v _ _ _).2 ⟨_,hw.2⟩⟩

/-- The quantitative real-algebraic input, restricted to the finite list of
quadrics of one path. The input count in the exponent includes both witnesses. -/
theorem path_component_bound_of_quadrics {ι : Type} [Fintype ι] (t : AlgebraicTree ι)
    (h : ℕ) (bits : Fin h → Bool)
    (hb : ∀ P : List (MvPolynomial (PathVars ι h) ℝ), (∀ p ∈ P, p.totalDegree ≤ 2) →
      ENat.card (ConnectedComponents (zeroLocus {p | p ∈ P})) ≤
        (3 : ℕ)^(Fintype.card (PathVars ι h))) :
    ENat.card (ConnectedComponents (pathRegion h t bits)) ≤ (3:ℕ)^(Fintype.card ι + 2*h) := by
  let L := pathSystem id h t bits
  let V := zeroLocus {p | p ∈ L}
  have project (z : V) : (z.val ∘ Sum.inl) ∈ pathRegion h t bits := by
    apply (pathSystem_correct id h t bits (z.val ∘ Sum.inl)).2
    refine ⟨z.val ∘ Sum.inr,?_⟩
    have hz : Sum.elim (z.val ∘ Sum.inl) (z.val ∘ Sum.inr) = z.val := by
      funext i; cases i <;> rfl
    rw [hz]
    exact z.property
  let f : V → pathRegion h t bits := fun z => ⟨z.val ∘ Sum.inl,project z⟩
  have hc : Continuous f := by
    apply Continuous.subtype_mk
    change Continuous fun z : V => z.val ∘ Sum.inl
    exact continuous_pi fun i => (continuous_apply (Sum.inl i : PathVars ι h)).comp continuous_subtype_val
  have hs : Function.Surjective f := by
    rintro ⟨x,hx⟩
    obtain ⟨w,hw⟩ := (pathSystem_correct id h t bits x).1 hx
    exact ⟨⟨Sum.elim x w,hw⟩,rfl⟩
  refine (Lower.card_components_le_of_surjective hc hs).trans ?_
  simpa [V,L,PathVars,Nat.mul_comm] using hb L (pathSystem_degree id h t bits)

/-- Ben-Or-style component estimate using two witnesses per visited vertex. -/
theorem component_bound_of_quadrics {ι : Type} [Fintype ι] {W : Set (ι → ℝ)}
    (t : AlgebraicTree ι) {h : ℕ} (ht : t.DecidesWithin W h)
    (hb : ∀ P : List (MvPolynomial (PathVars ι h) ℝ), (∀ p ∈ P, p.totalDegree ≤ 2) →
      ENat.card (ConnectedComponents (zeroLocus {p | p ∈ P})) ≤
        (3 : ℕ)^(Fintype.card (PathVars ι h))) :
    ENat.card (ConnectedComponents W) ≤ 2^h * (3:ℕ∞)^(Fintype.card ι+2*h) := by
  simpa using Lower.component_bound_of_path_cap t ht (K := 3^(Fintype.card ι+2*h))
    (fun bits => by simpa using t.path_component_bound_of_quadrics h bits hb)

end DCH.AlgebraicTree

namespace DCH.Lower

open DCH AlgebraicTree PolynomialRegion MvPolynomial

/-- Section 11's depth conclusion for every k+1-gap decision problem,
conditional on the quantitative bound for zero sets of quadrics. The
calculation recovers the printed denominator even with two auxiliary
coordinates per visited vertex. -/
theorem height_of_quadratic_variety_bound {n k h : ℕ} (hk : 10 ≤ k) (hkn : k ≤ n)
    (W : Set (Input n k)) (hcount : (k+1 : ℕ∞)^n ≤ ENat.card (ConnectedComponents W))
    (t : AlgebraicTree (Fin n ⊕ Fin k))
    (ht : t.DecidesWithin ((inputHomeomorph n k) ⁻¹' W) h)
    (hb : ∀ P : List (MvPolynomial (PathVars (Fin n ⊕ Fin k) h) ℝ),
      (∀ p ∈ P, p.totalDegree ≤ 2) →
      ENat.card (ConnectedComponents (zeroLocus {p | p ∈ P})) ≤
        (3 : ℕ)^(Fintype.card (PathVars (Fin n ⊕ Fin k) h))) :
    n * Real.logb 2 k / 57 ≤ h := by
  let e : ((inputHomeomorph n k) ⁻¹' W) ≃ₜ W :=
    (inputHomeomorph n k).subtype (fun _ => Iff.rfl)
  have hs := card_components_le_of_surjective e.continuous e.surjective
  have hpow : (k+1:ℕ∞)^n ≤ 2^h * (3:ℕ∞)^(n+k+2*h) :=
    hcount.trans <| hs.trans (by simpa using t.component_bound_of_quadrics ht hb)
  apply height_of_two_witness_power_bound hk hkn
  exact_mod_cast hpow

end DCH.Lower
