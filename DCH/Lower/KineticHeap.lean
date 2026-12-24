module

public import DCH.Lower.OracleBounds

/-! Theorem 33 for a kinetic heap with nondecreasing query times.
The result may supply an attaining line or only the minimum scalar value. -/

@[expose] public section

noncomputable section

namespace DCH.Lower

def kineticOracle (valueOnly fresh : Bool) : OracleInterface Point where
  input := id
  valid S y a := if a.1 then ∃ l ∈ S, (if valueOnly then a.2.1 = evalLine l y else a.2 = l) ∧
    ∀ l' ∈ S, evalLine l y ≤ evalLine l' y else S = ∅
  fresh := fresh
  kinetic := true

def lineInsert {α : Type} (i : α) (tag : ℕ) : OracleCall α :=
  ⟨false,.scale (-2) (.var i),.offset tag (.mul (.var i) (.var i)),fun _ => .always true⟩

def minimumCall {α : Type} (i : α) (t : ℝ) (valueOnly : Bool) : OracleCall α :=
  let b : ScalarExpr (α ⊕ Bool) := .var (.inl i)
  let a : ScalarExpr (α ⊕ Bool) := .var (.inr false)
  let d : ScalarExpr (α ⊕ Bool) := .var (.inr true)
  let v := if valueOnly then a else .add (.mul a b) d
  ⟨true,.var i,.scale 0 (.var i),fun present =>
    if present then .test (.offset (-t) (.add (.mul b b) v)) .positive true else .always false⟩

theorem minimum_test {α : Type} (v f : Bool) (z : α → ℝ) (i : α) {n : ℕ} (x : Fin n → ℝ)
    (hn : 0 < n) (a : Bool × Point)
    (h : (kineticOracle v f).valid (List.ofFn (taggedLine x)).toFinset (z i) a) :
    ((minimumCall i (n+1) v).check a.1).accept (resultVars z a.2.1 a.2.2) = true ↔
    ∀ j, (n:ℝ)+1 < (x j-z i)^2 + (j.val+1:ℝ) := by
  obtain ⟨present,p⟩ := a
  cases present with
  | false =>
    change (List.ofFn (taggedLine x)).toFinset = ∅ at h
    have hm : taggedLine x ⟨0,hn⟩ ∈ (List.ofFn (taggedLine x)).toFinset := by simp [List.mem_ofFn]
    rw [h] at hm
    exact False.elim (Finset.notMem_empty _ hm)
  | true =>
    change ∃ l ∈ (List.ofFn (taggedLine x)).toFinset, _ ∧ _ at h
    obtain ⟨l,hl,ha,hmin⟩ := h
    simp only [List.mem_toFinset,List.mem_ofFn] at hl
    obtain ⟨j,rfl⟩ := hl
    have hval : (if v then p.1 else evalLine p (z i)) = evalLine (taggedLine x j) (z i) := by
      cases v
      · simpa using congrArg (fun l => evalLine l (z i)) ha
      · exact ha
    have he : ((minimumCall i (n+1) v).check true).accept (resultVars z p.1 p.2) = true ↔
        (n:ℝ)+1 < (z i)^2 + evalLine (taggedLine x j) (z i) := by
      rw [←hval]
      cases v <;> simp [minimumCall,OracleTest.accept,ScalarExpr.value,resultVars,
        AlgebraicTree.Test.eval,evalLine,pow_two] <;> constructor <;> intro h <;> linarith
    rw [he]
    constructor
    · intro h z'
      have hh := hmin (taggedLine x z') (by simp [List.mem_ofFn])
      linarith [tagged_kinetic_gap x (z i) z']
    · intro h
      linarith [h j,tagged_kinetic_gap x (z i) j]

/-- Both heap result conventions satisfy the same lower bound, including an
implementation that requires every insertion to be fresh. -/
theorem kinetic_heap_insert {C : Type} {P : ExtremeProgram C} {v f : Bool} {rep}
    (H : OracleSpec (kineticOracle v f) P rep) {I q : ℕ → ℝ}
    (budget : OracleBudget (kineticOracle v f) P I q) (hi : ∀ n, 1 ≤ I n) (hq : ∀ n, 1 ≤ q n) :
    ∃ A > (0:ℝ), ∀ n : ℕ, 0 < n → max 1 (Real.logb 2 (n/q n)) ≤ A * I n := by
  obtain ⟨F,hF,hb⟩ := budget
  apply oracle_insert_cost 12 hF hi hq
  intro n k hk hkn
  let inserted (i : Fin n) := lineInsert (Sum.inl i : Fin n ⊕ Fin k) (i.val+1)
  let queries (j : Fin k) := minimumCall (Sum.inr j : Fin n ⊕ Fin k) (n+1) v
  have hc (j : Fin k) : (queries j).cost ≤ 12 := by
    cases v <;> simp [queries,minimumCall,OracleCall.cost,ScalarExpr.cost,OracleTest.cost]
  have hd := oracle_depth H hb hk (FreshInput n k) (freshInput_subset_disjoint n k) gapWitness_mem_fresh
    (List.ofFn inserted) (List.ofFn queries) (12*(n+k)) (by
      rw [List.map_append,List.sum_append,Nat.mul_add]
      apply Nat.add_le_add
      · have hh := oracle_cost_map (List.finRange n) inserted 12 (fun _ => by change 4 ≤ 12; decide)
        simpa [←List.ofFn_eq_map] using hh
      · simpa [←List.ofFn_eq_map] using oracle_cost_map (List.finRange k) queries 12 hc) (by
      intro x ho
      let a := x ∘ Sum.inl
      let y := x ∘ Sum.inr
      refine ⟨List.ofFn (taggedLine a),List.ofFn y,by simp,by simp,fun _ => ?_,fun _ => ?_,?_,?_⟩
      · rw [List.nodup_ofFn]; exact taggedLine_injective a
      · rw [List.pairwise_ofFn]
        exact fun i j hij => ((ordered_Ykeys x).1 ho hij).le
      · simp [oracleOps,List.map_ofFn,Function.comp_def,inserted,queries,lineInsert,minimumCall,
          OracleCall.operation,ScalarExpr.value,kineticOracle,taggedLine,scalarArg,insertOp,extremeOp,a,y,pow_two,add_comm]
      · intro pre ans hpre hans
        rw [OracleCall.accepts_split _ _ _ _ _ (by simpa using hpre) (by
          intro l hl b; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl; rfl),OracleCall.accepts_iff]
        have hm (j : Fin k) (b : Bool × Point) (hv : (kineticOracle v f).valid
            (List.ofFn (taggedLine a)).toFinset (y j) b) := minimum_test v f x (.inr j) a (by omega) b hv
        have hq : List.ofFn queries = (List.finRange k).map queries := List.ofFn_eq_map
        have hy : List.ofFn y = (List.finRange k).map y := List.ofFn_eq_map
        rw [hq,List.forall₂_map_left_iff]
        rw [hy,List.forall₂_map_left_iff] at hans
        have hall := forall₂_iff_all (T := fun j (b : Bool × Point) =>
          ((queries j).check b.1).accept (resultVars x b.2.1 b.2.2) = true)
          (fun j => ∀ i, (n:ℝ)+1 < (a i-y j)^2 + (i.val+1:ℝ)) hans (fun j _ b hv => hm j b hv)
        rw [hall]
        change _ ↔ StrictMono y ∧ _
        rw [and_iff_right ((ordered_Ykeys x).1 ho)]
        simp only [List.mem_finRange,forall_const]
        exact forall_comm)
  simpa using hd

end DCH.Lower
