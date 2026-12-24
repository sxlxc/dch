module

public import DCH.Lower.OracleBounds

/-! Corollary 32 for the inclusive predecessor with an optional result.
The data structure may overwrite its query argument register. -/

@[expose] public section

noncomputable section

namespace DCH.Lower

def predecessorOracle : OracleInterface ℝ where
  input := scalarArg
  valid S y a := if a.1 then a.2.1 ∈ S ∧ a.2.1 ≤ y ∧ ∀ x ∈ S, x ≤ y → x ≤ a.2.1
    else ∀ x ∈ S, y < x
  fresh := false
  kinetic := false

def scalarInsert {α : Type} (i : α) : OracleCall α :=
  ⟨false,.var i,.scale 0 (.var i),fun _ => .always true⟩

def predecessorCall {α : Type} (i : α) : OracleCall α :=
  ⟨true,.var i,.scale 0 (.var i),fun present =>
    if present then .test (.sub (.var (.inl i)) (.var (.inr false))) .zero false else .always true⟩

theorem predecessor_test {α : Type} (x : α → ℝ) (i : α) (S : Finset ℝ) (a : Bool × Point)
    (h : predecessorOracle.valid S (x i) a) :
    ((predecessorCall i).check a.1).accept (resultVars x a.2.1 a.2.2) = true ↔ x i ∉ S := by
  obtain ⟨b,p⟩ := a
  cases b with
  | false =>
    simp only [predecessorOracle,Bool.false_eq_true,ite_false] at h
    exact ⟨fun _ hm => (h _ hm).false,fun _ => rfl⟩
  | true =>
    have he := member_iff_predecessor_eq (S := (S : Set ℝ)) (b := x i) (some p.1) h
    simp only [Option.some.injEq,Finset.mem_coe] at he
    change (decide (x i - p.1 = 0) == false) = true ↔ _
    simp [sub_eq_zero]
    exact (not_congr eq_comm).trans he.not.symm

theorem predecessor_depth {C : Type} {P : ExtremeProgram C} {rep} (H : OracleSpec predecessorOracle P rep)
    {I q : ℕ → ℝ} {F : ℝ}
    (hb : ∀ xs ys, (predecessorOracle.fresh = true → xs.Nodup) →
      (predecessorOracle.kinetic = true → ys.Pairwise (· ≤ ·)) → ∀ ans v c,
      ExtremeBatch P P.empty (oracleOps predecessorOracle xs ys) ans v c →
        c ≤ F*(xs.length*I xs.length + ys.length*q xs.length))
    {n k : ℕ} (hk : 10 ≤ k) (xs ys : List (Fin n ⊕ Fin k))
    (hs : ∀ x : Fin n ⊕ Fin k → ℝ, inputHomeomorph n k x ∈ DisjointInput n k ↔
      ((Ykeys n k).map x).Pairwise (· < ·) ∧ ∀ b ∈ ys.map x, b ∉ xs.map x) :
    n * Real.logb 2 k / 57 ≤ (⌊F*(xs.length*I xs.length + ys.length*q xs.length)⌋₊:ℕ) +
      12*(xs.length+ys.length:ℝ)+2+2*k+3 := by
  have hd := oracle_depth H hb hk (DisjointInput n k) Set.Subset.rfl
    (fun g => freshInput_subset_disjoint _ _ (gapWitness_mem_fresh g))
    (xs.map scalarInsert) (ys.map predecessorCall) (12*(xs.length+ys.length)) (by
      rw [List.map_append,List.sum_append,Nat.mul_add]
      exact Nat.add_le_add (oracle_cost_map xs scalarInsert 12 (fun _ => by change 2 ≤ 12; decide))
        (oracle_cost_map ys predecessorCall 12 (fun _ => by change 4 ≤ 12; decide))) (by
      intro x ho
      refine ⟨xs.map x,ys.map x,by simp,by simp,(by simp [predecessorOracle]),(by simp [predecessorOracle]),?_,?_⟩
      · simp [oracleOps,predecessorOracle,OracleCall.operation,scalarInsert,predecessorCall,
          ScalarExpr.value,scalarArg,insertOp,extremeOp,Function.comp_def]
      · intro pre ans hpre ha
        rw [OracleCall.accepts_split _ _ _ _ _ (by simpa using hpre) (by
          intro k hk b; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk; rfl),OracleCall.accepts_iff,
          List.forall₂_map_left_iff,hs, and_iff_right ho]
        rw [List.forall₂_map_left_iff] at ha
        have hall := forall₂_iff_all (T := fun i (a : Bool × Point) =>
          ((predecessorCall i).check a.1).accept (resultVars x a.2.1 a.2.2) = true)
          (fun i => x i ∉ (xs.map x).toFinset) ha (fun i _ a hi => predecessor_test x i _ a hi)
        rw [hall]
        simp only [List.mem_toFinset]
        constructor
        · intro h y hy
          obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
          exact h i hi
        · exact fun h i hi => h _ (List.mem_map.mpr ⟨i,hi,rfl⟩))
  simpa using hd

/-- The query and insertion trade-offs, with both reductions starting from an
empty machine and using its actual total batch cost. -/
theorem predecessor_bounds {C : Type} {P : ExtremeProgram C} {rep} (hs : OracleSpec predecessorOracle P rep)
    {I q : ℕ → ℝ} (budget : OracleBudget predecessorOracle P I q) (hi : ∀ n, 1 ≤ I n) (hq : ∀ n, 1 ≤ q n) :
    (∃ A > (0:ℝ), ∀ k : ℕ, 10 ≤ k → Real.logb 2 k ≤ A*q k) ∧
    (∃ A > (0:ℝ), ∀ n : ℕ, 0 < n → max 1 (Real.logb 2 (n/q n)) ≤ A*I n) := by
  obtain ⟨F,hF,hb⟩ := budget
  constructor
  · apply oracle_query_cost 12 hF hi hq
    intro n k hk _
    simpa using predecessor_depth hs hb hk (Ykeys n k) (Xkeys n k) input_iff_swapped_lists
  · apply oracle_insert_cost 12 hF hi hq
    intro n k hk _
    simpa using predecessor_depth hs hb hk (Xkeys n k) (Ykeys n k) input_iff_lists

end DCH.Lower
