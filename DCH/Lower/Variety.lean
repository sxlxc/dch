module

public import DCH.Lower.Cells
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Topology.Algebra.MvPolynomial

/-! Ben-Or's Theorem 2 reduces finitely many simultaneous polynomial equalities
and inequalities to an algebraic variety. Positivity constraints are first
tightened by an input-independent epsilon, then realized by square witnesses.
Only the quantitative Milnor bound on algebraic varieties is external here. -/

@[expose] public section

noncomputable section

namespace DCH.Lower

/-- Coordinate projection maps the components of the source onto those
of the target whenever the map itself is continuous and surjective. -/
theorem card_components_le_of_surjective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hc : Continuous f) (hs : Function.Surjective f) :
    ENat.card (ConnectedComponents Y) ≤ ENat.card (ConnectedComponents X) := by
  obtain ⟨inv,hinv⟩ := (hc.connectedComponentsMap_surjective hs).hasRightInverse
  exact ENat.card_le_card_of_injective hinv.injective

/-- Simultaneous equations and signed inequalities, as in Ben-Or, eq. (I). -/
structure PolynomialRegion (ι κ : Type) where
  equations : Set (MvPolynomial ι ℝ)
  inequality : κ → MvPolynomial ι ℝ
  strict : κ → Bool

namespace PolynomialRegion

variable {ι κ : Type} (R : PolynomialRegion ι κ)

def carrier : Set (ι → ℝ) := {x |
  (∀ p ∈ R.equations, MvPolynomial.eval x p = 0) ∧ ∀ i,
    if R.strict i then 0 < MvPolynomial.eval x (R.inequality i)
    else 0 ≤ MvPolynomial.eval x (R.inequality i)}

def margin (ε : ℝ) (i : κ) : ℝ := if R.strict i then ε else 0

def closedCore (ε : ℝ) : Set (ι → ℝ) := {x |
  (∀ p ∈ R.equations, MvPolynomial.eval x p = 0) ∧
    ∀ i, R.margin ε i ≤ MvPolynomial.eval x (R.inequality i)}

theorem closedCore_subset {ε : ℝ} (he : 0 < ε) : R.closedCore ε ⊆ R.carrier := by
  rintro x ⟨hq, hp⟩
  refine ⟨hq, fun i => ?_⟩
  have h := hp i
  cases hi : R.strict i <;> simp [margin,hi] at h ⊢
  · exact h
  · exact he.trans_le h

/-- One extra coordinate per inequality. The equalities retain their old degree
or become quadratic in the new coordinates. -/
def liftEquations (ε : ℝ) : Set (MvPolynomial (ι ⊕ κ) ℝ) :=
  MvPolynomial.rename Sum.inl '' R.equations ∪ Set.range (fun i =>
    MvPolynomial.rename Sum.inl (R.inequality i) -
    ((MvPolynomial.X (Sum.inr i))^2 + MvPolynomial.C (R.margin ε i)))

def zeroLocus {σ : Type} (P : Set (MvPolynomial σ ℝ)) : Set (σ → ℝ) :=
  {u | ∀ p ∈ P, MvPolynomial.eval u p = 0}

theorem mem_lift_iff (ε : ℝ) (u : ι ⊕ κ → ℝ) :
    u ∈ zeroLocus (R.liftEquations ε) ↔
    (∀ p ∈ R.equations, MvPolynomial.eval (u ∘ Sum.inl) p = 0) ∧
    ∀ i, MvPolynomial.eval (u ∘ Sum.inl) (R.inequality i) =
      (u (Sum.inr i))^2 + R.margin ε i := by
  constructor
  · intro h
    constructor
    · intro p hp
      have he := h _ (Or.inl ⟨p,hp,rfl⟩)
      simpa [MvPolynomial.eval_rename] using he
    · intro i
      have hi := h _ (Or.inr ⟨i,rfl⟩)
      simpa [MvPolynomial.eval_rename, sub_eq_zero] using hi
  · rintro ⟨he,hi⟩ _ (⟨p,hp,rfl⟩ | ⟨i,rfl⟩)
    · simpa [MvPolynomial.eval_rename] using he p hp
    · simpa [MvPolynomial.eval_rename, sub_eq_zero] using hi i

theorem project_lift (ε : ℝ) :
    (fun (u : ι ⊕ κ → ℝ) => u ∘ Sum.inl) '' zeroLocus (R.liftEquations ε) = R.closedCore ε := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨he,hi⟩ := (R.mem_lift_iff ε u).1 hu
    exact ⟨he,fun i => by linarith [hi i, sq_nonneg (u (.inr i))]⟩
  · rintro ⟨he,hi⟩
    let w (i : κ) := Real.sqrt (MvPolynomial.eval x (R.inequality i) - R.margin ε i)
    refine ⟨Sum.elim x w,(R.mem_lift_iff _ _).2 ⟨he,fun i => ?_⟩,rfl⟩
    have h := Real.sq_sqrt (sub_nonneg.mpr (hi i))
    change MvPolynomial.eval x (R.inequality i) = w i ^ 2 + _
    dsimp [w]
    linarith

theorem core_component_bound (ε : ℝ) :
    ENat.card (ConnectedComponents (R.closedCore ε)) ≤
    ENat.card (ConnectedComponents (zeroLocus (R.liftEquations ε))) := by
  let f : zeroLocus (R.liftEquations ε) → R.closedCore ε :=
    fun z => ⟨z.val ∘ Sum.inl, R.project_lift ε ▸ ⟨z.val,z.property,rfl⟩⟩
  have cf : Continuous f := by
    apply Continuous.subtype_mk
    change Continuous (fun z : zeroLocus (R.liftEquations ε) => z.val ∘ Sum.inl)
    exact continuous_pi fun i => (continuous_apply (Sum.inl i : ι ⊕ κ)).comp continuous_subtype_val
  apply card_components_le_of_surjective cf
  intro y
  have h := (Set.ext_iff.mp (R.project_lift ε) y.val).mpr y.property
  obtain ⟨u,hu,he⟩ := h
  exact ⟨⟨u,hu⟩,Subtype.ext he⟩

theorem lift_degree {d : ℕ} (hd : 2 ≤ d) (he : ∀ p ∈ R.equations, p.totalDegree ≤ d)
    (hi : ∀ i, (R.inequality i).totalDegree ≤ d) (ε : ℝ) :
    ∀ p ∈ R.liftEquations ε, p.totalDegree ≤ d := by
  rintro _ (⟨p,hp,rfl⟩ | ⟨i,rfl⟩)
  · exact (MvPolynomial.totalDegree_rename_le _ _).trans (he p hp)
  · apply (MvPolynomial.totalDegree_sub _ _).trans
    refine max_le ((MvPolynomial.totalDegree_rename_le _ _).trans (hi i)) ?_
    apply (MvPolynomial.totalDegree_add _ _).trans
    simpa using hd

/-- Every finite set of representative inputs survives in a single closed core. -/
theorem finite_points_in_core [Finite κ] {N : ℕ} (x : Fin N → R.carrier) :
    ∃ ε > 0, ∀ a, (x a).val ∈ R.closedCore ε := by
  classical
  let v (z : Fin N × κ) : {r : ℝ // 0 < r} := if hs : R.strict z.2 then
    ⟨_, by simpa [hs] using (x z.1).property.2 z.2⟩
    else ⟨1,by norm_num⟩
  obtain ⟨ε,hlo⟩ := Finite.exists_ge v
  refine ⟨ε.val,ε.property,fun a => ⟨(x a).property.1,fun i => ?_⟩⟩
  have hi := hlo (a,i)
  cases hs : R.strict i
  · simpa [margin,hs] using (x a).property.2 i
  · change ε.val ≤ (v (a,i)).val at hi
    simpa [margin,v,hs] using hi

/-- It suffices to count finitely many distinct representatives at a time.
This avoids assuming in advance that a semialgebraic set has finitely many
components. -/
theorem component_bound_of_cores [Finite κ] (N : ℕ)
    (hc : ∀ ε > 0, ENat.card (ConnectedComponents (R.closedCore ε)) ≤ N) :
    ENat.card (ConnectedComponents R.carrier) ≤ N := by
  classical
  by_contra! h
  have hem : Nonempty (Fin (N+1) ↪ ConnectedComponents R.carrier) := by
    rcases finite_or_infinite (ConnectedComponents R.carrier) with hf | hi
    · let _ := Fintype.ofFinite (ConnectedComponents R.carrier)
      apply Function.Embedding.nonempty_of_card_le
      simpa using (show N+1 ≤ Fintype.card (ConnectedComponents R.carrier) by
        simpa using h)
    · exact ⟨(Fin.valEmbedding).trans (Infinite.natEmbedding _)⟩
  obtain ⟨emb⟩ := hem
  choose x hx using fun i => ConnectedComponents.surjective_coe (emb i)
  obtain ⟨ε,hε,hcore⟩ := R.finite_points_in_core x
  let inc : R.closedCore ε → R.carrier := fun y => ⟨y.val, R.closedCore_subset hε y.property⟩
  have hcont : Continuous inc := continuous_subtype_val.subtype_mk _
  let f (i : Fin (N+1)) : ConnectedComponents (R.closedCore ε) := .mk ⟨(x i).val,hcore i⟩
  have hinj : Function.Injective f := by
    intro i j he
    apply emb.injective
    rw [← hx i, ← hx j]
    exact congrArg hcont.connectedComponentsMap he
  have hbound := (ENat.card_le_card_of_injective hinj).trans (hc ε hε)
  have hh : ((N+1:ℕ) : ℕ∞) ≤ N := by simpa using hbound
  exact (Nat.not_succ_le_self N) (ENat.natCast_le_natCast.mp hh)

/-- Ben-Or's Theorem 2 in the case required for Theorem 3, conditional only
on the corresponding bound for *pure algebraic varieties*. The upper bound
is weakened to 3^dimension, exactly the estimate used for each path. -/
theorem quadratic_region_of_variety_bound [Fintype ι] [Fintype κ]
    (he : ∀ p ∈ R.equations, p.totalDegree ≤ 2)
    (hi : ∀ i, (R.inequality i).totalDegree ≤ 2)
    (hvar : ∀ P : Set (MvPolynomial (ι ⊕ κ) ℝ), (∀ p ∈ P, p.totalDegree ≤ 2) →
      ENat.card (ConnectedComponents (zeroLocus P)) ≤ (3 : ℕ)^(Fintype.card ι + Fintype.card κ)) :
    ENat.card (ConnectedComponents R.carrier) ≤ (3 : ℕ)^(Fintype.card ι + Fintype.card κ) := by
  apply R.component_bound_of_cores
  intro ε _
  exact (R.core_component_bound ε).trans (hvar _ (R.lift_degree le_rfl he hi ε))

end PolynomialRegion
end DCH.Lower
