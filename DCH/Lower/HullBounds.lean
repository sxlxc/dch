module

public import DCH.Lower.HullBatch
public import DCH.Lower.MembershipBounds

/-! Section 11's two extreme-query reductions on the algebraic real-RAM. -/

@[expose] public section

noncomputable section

namespace DCH.Lower

open AlgebraicTree

def taggedKeys (n k : ℕ) : List ((Fin n ⊕ Fin k) × ℕ) :=
  List.ofFn (fun i : Fin n => (Sum.inl i,i.val+1))

def plainKeys (n k : ℕ) : List ((Fin n ⊕ Fin k) × ℕ) :=
  List.ofFn (fun j : Fin k => (Sum.inr j,0))

@[simp] theorem length_taggedKeys (n k : ℕ) : (taggedKeys n k).length = n := by simp [taggedKeys]
@[simp] theorem length_plainKeys (n k : ℕ) : (plainKeys n k).length = k := by simp [plainKeys]

theorem taggedKeys_points {n k : ℕ} (x : Fin n ⊕ Fin k → ℝ) :
    (taggedKeys n k).map (insertedPoint x) = List.ofFn (taggedPoint (x ∘ Sum.inl)) := by
  simp [taggedKeys,List.map_ofFn,insertedPoint,Function.comp_def]
  rfl

theorem taggedKeys_set {n k : ℕ} (x : Fin n ⊕ Fin k → ℝ) :
    ((taggedKeys n k).map (insertedPoint x)).toFinset = taggedSet (x ∘ Sum.inl) := by
  ext p
  simp [taggedKeys_points,taggedSet,List.mem_ofFn]

theorem plainKeys_points {n k : ℕ} (x : Fin n ⊕ Fin k → ℝ) :
    (plainKeys n k).map (insertedPoint x) = ((Ykeys n k).map x).map parabolaPoint := by
  simp [plainKeys,Ykeys,List.map_ofFn,insertedPoint,parabolaPoint,Function.comp_def]

theorem forall₂_iff_all {α β : Type} {R T : α → β → Prop} (Q : α → Prop)
    {ys : List α} {ps : List β} (hr : List.Forall₂ R ys ps)
    (ht : ∀ i ∈ ys, ∀ p, R i p → (T i p ↔ Q i)) :
    List.Forall₂ T ys ps ↔ ∀ i ∈ ys, Q i := by
  induction hr with
  | nil => simp
  | @cons i p ys ps h _ ih =>
    rw [List.forall₂_cons,ht i (by simp) p h,ih (fun j hj => ht j (by simp [hj]))]
    simp

theorem fresh_test_semantics {n k : ℕ} (x : Fin n ⊕ Fin k → ℝ) (ps : List Point)
    (hsort : ((Ykeys n k).map x).Pairwise (· < ·))
    (hv : List.Forall₂ (fun d p => ValidAnswer ((taggedKeys n k).map (insertedPoint x)).toFinset
      (.extreme d) (.extreme p)) ((Ykeys n k).map (queryDirection x)) ps) :
    List.Forall₂ (fun i p => (TestMode.gap ((n:ℝ)+1)).accept (x i) p = true) (Ykeys n k) ps ↔
      inputHomeomorph n k x ∈ FreshInput n k := by
  rw [taggedKeys_set,List.forall₂_map_left_iff] at hv
  have hall := forall₂_iff_all (T := fun i p => (TestMode.gap ((n:ℝ)+1)).accept (x i) p = true)
    (fun j => ∀ i : Fin n, (n:ℝ)+1 < (x (.inl i)-x j)^2 + (i.val+1:ℝ)) hv
    (fun j _ p hj => by simpa [TestMode.accept] using valid_fresh_extreme_test (x ∘ Sum.inl) (x j) p hj)
  rw [hall]
  have hs := (ordered_Ykeys x).1 hsort
  change _ ↔ StrictMono (x ∘ Sum.inr) ∧ _
  simp only [hs,true_and,Ykeys,List.forall_mem_ofFn_iff]
  exact forall_comm

theorem plain_test_semantics {n k : ℕ} (x : Fin n ⊕ Fin k → ℝ) (ps : List Point)
    (hsort : ((Ykeys n k).map x).Pairwise (· < ·))
    (hv : List.Forall₂ (fun d p => ValidAnswer ((plainKeys n k).map (insertedPoint x)).toFinset
      (.extreme d) (.extreme p)) ((Xkeys n k).map (queryDirection x)) ps) :
    List.Forall₂ (fun i p => TestMode.contact.accept (x i) p = true) (Xkeys n k) ps ↔
      inputHomeomorph n k x ∈ DisjointInput n k := by
  have hi : ((plainKeys n k).map (insertedPoint x)).toFinset =
      ((Ykeys n k).map x).toFinset.image parabolaPoint := by
    rw [plainKeys_points]
    ext p
    simp only [List.mem_toFinset,Finset.mem_image,List.mem_map]
  rw [hi,List.forall₂_map_left_iff] at hv
  have hall := forall₂_iff_all (T := fun i p => TestMode.contact.accept (x i) p = true)
    (fun i => x i ∉ (Ykeys n k).map x) hv (fun i _ p hj => by
      simpa [TestMode.accept] using (valid_extreme_iff_member ((Ykeys n k).map x).toFinset (x i) p hj).not.symm)
  rw [hall,input_iff_swapped_lists]
  rw [and_iff_right hsort]
  exact ⟨fun h _ hb => by obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hb; exact h i hi,
    fun h i hi => h _ (List.mem_map.mpr ⟨i,hi,rfl⟩)⟩

theorem hull_batch_depth {C : Type} {P : ExtremeProgram C} {rep} (hs : ExtremeSpec P rep)
    {I q : ℕ → ℝ} {F : ℝ}
    (hbudget : ∀ (xs ds : List Point), xs.Nodup → (∀ v ∈ ds, v ≠ 0) →
      ∀ ans v c, ExtremeBatch P P.empty (xs.map insertOp ++ ds.map extremeOp) ans v c →
      c ≤ F*(xs.length*I xs.length + ds.length*q xs.length))
    {n k : ℕ} (hk : 10 ≤ k) (hkn : k ≤ n) (xs : List ((Fin n ⊕ Fin k) × ℕ))
    (ys : List (Fin n ⊕ Fin k)) (mode : TestMode) (W : Set (Input n k))
    (hW : W ⊆ DisjointInput n k) (hw : ∀ g, gapWitness g ∈ W)
    (hne : xs ≠ []) (hf : ∀ x : Fin n ⊕ Fin k → ℝ, ((Ykeys n k).map x).Pairwise (· < ·) →
      (xs.map (insertedPoint x)).Nodup)
    (hsem : ∀ (x : Fin n ⊕ Fin k → ℝ) ps, ((Ykeys n k).map x).Pairwise (· < ·) →
      List.Forall₂ (fun d p => ValidAnswer (xs.map (insertedPoint x)).toFinset (.extreme d) (.extreme p))
        (ys.map (queryDirection x)) ps →
      (List.Forall₂ (fun i p => mode.accept (x i) p = true) ys ps ↔ inputHomeomorph n k x ∈ W))
    (hsort : ∀ x, inputHomeomorph n k x ∈ W → ((Ykeys n k).map x).Pairwise (· < ·)) :
    n * Real.logb 2 k / 57 ≤ (⌊F * (xs.length * I xs.length + ys.length * q xs.length)⌋₊ : ℕ) +
      11*(xs.length+ys.length:ℝ)+2+2*(k:ℝ)+3 := by
  have _ := hkn
  let seed : Fin n ⊕ Fin k := .inr ⟨0,by omega⟩
  let fuel := ⌊F * (xs.length * I xs.length + ys.length * q xs.length)⌋₊
  have ht := hull_decision_tree hs seed fuel (Ykeys n k) xs ys mode ((inputHomeomorph n k) ⁻¹' W)
    hne hf hsem hsort (fun x bs s c ho hc => Nat.le_floor (by
      simpa using hbudget _ _ (hf x ho) (by
        intro d hd
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hd
        exact legal_extreme_direction _) bs s c hc))
  simpa [fuel] using height_of_gap_witnesses hk W hW hw _ ht

/-- Both clauses of Theorem 2 for a fresh-only algebraic RAM. The joint budget is only invoked
on valid runs with distinct point inputs. -/
theorem semidynamic_hull_batch {C : Type} {P : ExtremeProgram C} {rep}
    (hs : ExtremeSpec P rep) {I q : ℕ → ℝ} (hb : ExtremeBatchBudget P I q)
    (hi : ∀ n, 1 ≤ I n) (hq : ∀ n, 1 ≤ q n) :
    (∃ A > (0:ℝ), ∀ k : ℕ, 10 ≤ k → Real.logb 2 k ≤ A*q k) ∧
    (∃ A > (0:ℝ), ∀ n : ℕ, 0 < n → max 1 (Real.logb 2 (n/q n)) ≤ A * I n) := by
  obtain ⟨F,hF,hbudget⟩ := hb
  constructor
  · refine ⟨57*(F+11),by linarith,fun k hk => ?_⟩
    have hres := query_of_mixed_budget (k := k) ((F+11)*q k) (F*(k*I k)+13*k+5) (by
      intro n hn
      have hne : plainKeys n k ≠ [] := by
        intro h; have he := congrArg List.length h; simp at he; omega
      have hf (x : Fin n ⊕ Fin k → ℝ) (ho : ((Ykeys n k).map x).Pairwise (· < ·)) :
          ((plainKeys n k).map (insertedPoint x)).Nodup := by
        rw [plainKeys_points]
        exact ho.nodup.map (fun _ _ h => congrArg Prod.fst h)
      have hlim := hull_batch_depth hs hbudget hk hn (plainKeys n k) (Xkeys n k) .contact _
        (Set.Subset.rfl) (fun g => freshInput_subset_disjoint _ _ (gapWitness_mem_fresh g)) hne hf plain_test_semantics
        (fun x hx => (ordered_Ykeys x).2 hx.1)
      simp only [length_Xkeys,length_plainKeys] at hlim
      have hpre : 0 ≤ (k:ℝ)*I k := mul_nonneg (Nat.cast_nonneg _) (by linarith [hi k])
      have hqueries : (n:ℝ) ≤ n*q k := by
        nlinarith [mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ q k-1 by linarith [hq k])]
      have hfloor := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ F)
        (add_nonneg hpre ((Nat.cast_nonneg n).trans hqueries)))
      nlinarith)
    linarith
  · refine ⟨229*(F+20),by linarith,fun n hn => ?_⟩
    apply insert_of_mixed_budget hn (hi n) (hq n) (show 1 ≤ F+20 by linarith)
    intro k hk hkn
    have hne : taggedKeys n k ≠ [] := by
      intro h; have he := congrArg List.length h; simp at he; omega
    have hf (x : Fin n ⊕ Fin k → ℝ) : ((taggedKeys n k).map (insertedPoint x)).Nodup := by
      rw [taggedKeys_points,List.nodup_ofFn]
      exact taggedPoint_injective _
    have hlim := hull_batch_depth hs hbudget hk hkn (taggedKeys n k) (Ykeys n k) (.gap (n+1)) _
      (freshInput_subset_disjoint n k) gapWitness_mem_fresh hne (fun x _ => hf x) fresh_test_semantics
      (fun x hx => (ordered_Ykeys x).2 hx.1)
    simp only [length_Ykeys,length_taggedKeys] at hlim
    have hnR : (0:ℝ) ≤ n := by positivity
    have hkR : (10:ℝ) ≤ k := by exact_mod_cast hk
    have hiR : 0 ≤ (n:ℝ)*I n := mul_nonneg hnR (by linarith [hi n])
    have hqR : 0 ≤ (k:ℝ)*q n := mul_nonneg (by positivity) (by linarith [hq n])
    have hf := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ F) (add_nonneg hiR hqR))
    nlinarith [mul_nonneg (show 0 ≤ F by linarith) (show 0 ≤ (n:ℝ)+k by positivity)]

end DCH.Lower
