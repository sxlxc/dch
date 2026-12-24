module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic

/-! The connected-component argument of Section 11, including fresh-only insertions. -/

@[expose] public section

namespace DCH.Lower

abbrev Input (n k : ℕ) := (Fin n → ℝ) × (Fin k → ℝ)

/-- Paper Definition 27. The first list may have repetitions. -/
def DisjointInput (n k : ℕ) : Set (Input n k) :=
  {z | StrictMono z.2 ∧ ∀ i j, z.1 i ≠ z.2 j}

/-- Accepted inputs for the reduction with a different tag on every inserted record.
The tag is the paper Blueprint's one-based insertion index. -/
def FreshInput (n k : ℕ) : Set (Input n k) :=
  {z | StrictMono z.2 ∧ ∀ i j, (n : ℝ) + 1 < (z.1 i - z.2 j)^2 + (i.val + 1 : ℝ)}

theorem freshInput_subset_disjoint (n k : ℕ) : FreshInput n k ⊆ DisjointInput n k := by
  rintro z ⟨hs, h⟩
  refine ⟨hs, fun i j hij => ?_⟩
  have hb := h i j
  rw [hij, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add] at hb
  have : (i.val : ℝ) < n := by exact_mod_cast i.isLt
  linarith

/-- A fixed representative of each gap pattern, with spacing large enough for the
fresh-insertion reduction. The gap numbered zero precedes the first separator. -/
def gapWitness {n k : ℕ} (g : Fin n → Fin (k+1)) : Input n k :=
  (fun i => 2 * (n+1 : ℝ) * (2 * ((g i).val : ℝ) + 1),
   fun j => 2 * (n+1 : ℝ) * (2 * (j.val : ℝ) + 2))

theorem gapWitness_left {n k : ℕ} (g : Fin n → Fin (k+1)) (i : Fin n) (j : Fin k)
    (h : (g i).val ≤ j.val) :
    (gapWitness g).1 i + 2 * (n+1 : ℝ) ≤ (gapWitness g).2 j := by
  have hx : ((g i).val : ℝ) ≤ j.val := by exact_mod_cast h
  dsimp [gapWitness]
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr hx)]

theorem gapWitness_right {n k : ℕ} (g : Fin n → Fin (k+1)) (i : Fin n) (j : Fin k)
    (h : j.val < (g i).val) :
    (gapWitness g).2 j + 2 * (n+1 : ℝ) ≤ (gapWitness g).1 i := by
  have hx : (j.val : ℝ) + 1 ≤ (g i).val := by exact_mod_cast h
  dsimp [gapWitness]
  nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) by positivity) (sub_nonneg.mpr hx)]

theorem gapWitness_mem_fresh {n k : ℕ} (g : Fin n → Fin (k+1)) :
    gapWitness g ∈ FreshInput n k := by
  constructor
  · intro a b h
    have hl : (a.val : ℝ) < b.val := by exact_mod_cast h
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  · intro i j
    let x := (gapWitness g).1 i - (gapWitness g).2 j
    change (n : ℝ) + 1 < x^2 + (i.val + 1 : ℝ)
    have hn : 0 ≤ (n : ℝ) := by positivity
    have hi : 0 ≤ (i.val : ℝ) := by positivity
    by_cases h : (g i).val ≤ j.val
    · have hl := gapWitness_left g i j h
      have hx : x ≤ -(2 * (n+1 : ℝ)) := by dsimp [x]; linarith
      nlinarith [mul_nonneg (show 0 ≤ -x-1 by linarith) (show 0 ≤ -x by linarith)]
    · have hr := gapWitness_right g i j (lt_of_not_ge h)
      have hx : 2 * (n+1 : ℝ) ≤ x := by dsimp [x]; linarith
      nlinarith [mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ x by linarith)]

/-- Along a connected component of any subset of the decision set, no input
coordinate can change sides relative to a moving separator. -/
theorem sameComponent_side {n k : ℕ} {W : Set (Input n k)} (hW : W ⊆ DisjointInput n k)
    {a b : W} (heq : ConnectedComponents.mk a = ConnectedComponents.mk b)
    (i : Fin n) (j : Fin k) (ha : a.val.1 i < a.val.2 j) : b.val.1 i < b.val.2 j := by
  by_contra! hb
  have hf : Continuous (fun z : W => z.val.1 i) :=
    (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)
  have hg : Continuous (fun z : W => z.val.2 j) :=
    (continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)
  obtain ⟨z, _, hz⟩ := isConnected_connectedComponent.isPreconnected.intermediate_value₂
    (ConnectedComponents.coe_eq_coe'.mp heq) mem_connectedComponent
    hf.continuousOn hg.continuousOn ha.le hb
  exact (hW z.property).2 i j hz

private theorem gapPattern_le {n k : ℕ} {W : Set (Input n k)}
    (hW : W ⊆ DisjointInput n k) (hw : ∀ g, gapWitness g ∈ W)
    {g f : Fin n → Fin (k+1)}
    (heq : ConnectedComponents.mk (⟨gapWitness g, hw g⟩ : W) =
           ConnectedComponents.mk (⟨gapWitness f, hw f⟩ : W)) (i : Fin n) : f i ≤ g i := by
  by_contra! h
  have hlt : (g i).val < (f i).val := h
  let j : Fin k := ⟨(g i).val, by have := (f i).isLt; omega⟩
  have hl := gapWitness_left g i j (le_refl _)
  have hr := gapWitness_right f i j hlt
  have hgap := sameComponent_side hW heq i j (by dsimp; linarith [Nat.cast_nonneg (α := ℝ) n])
  dsimp at hgap
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Both decision sets admit at least one distinct connected component per
choice of the gap of each of the n (labelled) real inputs. -/
theorem gap_component_count {n k : ℕ} {W : Set (Input n k)} (hW : W ⊆ DisjointInput n k)
    (hw : ∀ g, gapWitness g ∈ W) :
    (k+1 : ℕ∞)^n ≤ ENat.card (ConnectedComponents W) := by
  let φ : (Fin n → Fin (k+1)) → ConnectedComponents W :=
    fun g => ConnectedComponents.mk (⟨gapWitness g, hw g⟩ : W)
  have hinj : Function.Injective φ := fun _ _ h =>
    funext fun i => le_antisymm (gapPattern_le hW hw h.symm i) (gapPattern_le hW hw h i)
  simpa [ENat.card_eq_coe_fintype_card] using ENat.card_le_card_of_injective hinj

theorem disjoint_component_count (n k : ℕ) :
    (k+1 : ℕ∞)^n ≤ ENat.card (ConnectedComponents (DisjointInput n k)) :=
  gap_component_count (fun _ h => h) (fun g => freshInput_subset_disjoint n k (gapWitness_mem_fresh g))

theorem fresh_component_count (n k : ℕ) :
    (k+1 : ℕ∞)^n ≤ ENat.card (ConnectedComponents (FreshInput n k)) :=
  gap_component_count (freshInput_subset_disjoint n k) gapWitness_mem_fresh

end DCH.Lower
