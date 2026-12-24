module

public import DCH.Lower.OracleBounds
public import DCH.Lower.Amortized

/-! The tangent-only lower bound of Section 11. All data points lie strictly
above the query axis. The counterclockwise contact ray therefore suffices,
also for a singleton or a segment. Distinct insertion tags allow repeated
source keys while meeting the public hull's freshness precondition. -/

@[expose] public section

noncomputable section

namespace DCH.Lower

/-- Only the left contact point returned at an exterior query is read. -/
def tangentOracle : OracleInterface Point where
  input := id
  fresh := true
  kinetic := false
  valid S y a := S.Nonempty → (∀ p ∈ S, 0 < p.2) →
    a.2 ∈ convexHull ℝ (S : Set Point) ∧ ∀ p ∈ S, 0 ≤ turn (scalarArg y) a.2 p

private theorem hull_above_axis {S : Finset Point} (h : ∀ p ∈ S, 0 < p.2) :
    convexHull ℝ (S : Set Point) ⊆ {p | 0 < p.2} :=
  convexHull_min h (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)

/-- The public tangent answer, restricted to the part read by the reduction. -/
def leftContactPoint : Answer → Point
  | .outside l _ => l.a
  | _ => 0

theorem validAnswer_tangentOracle {S : Finset Point} {y : ℝ} {a : Answer}
    (h : ValidAnswer S (.tangent (scalarArg y)) a) :
    tangentOracle.valid S y (true,leftContactPoint a) := by
  intro hn hpos
  let K := convexHull ℝ (S : Set Point)
  have hq : scalarArg y ∉ K := fun hm => (lt_irrefl (0 : ℝ)) (hull_above_axis hpos hm)
  have contact_mem {q p : Point} {b : Bool} {f : Face} (hc : Contact K q p b f) :
      segment ℝ f.a f.b ⊆ K := by rw [←hc.2.2.2]; exact Set.inter_subset_left
  cases a with
  | done | extreme _ => contradiction
  | empty => exact (hn.ne_empty h).elim
  | interior => exact (hq (interior_subset h)).elim
  | edge f =>
    obtain ⟨_,hqf,hl|hr⟩ := h
    · exact (hq (contact_mem hl (openSegment_subset_segment _ _ _ hqf))).elim
    · exact (hq (contact_mem hr (openSegment_subset_segment _ _ _ hqf))).elim
  | vertex ns =>
    apply False.elim
    apply hq
    cases ns with
    | isolated => rw [show K = {scalarArg y} from h]; simp
    | endpoint p => rw [show K = segment ℝ (scalarArg y) p from h.2]; exact left_mem_segment ..
    | polygon p q => exact contact_mem h.2.1 (left_mem_segment ..)
  | outside l r =>
    obtain ⟨_,hl,_⟩ := h
    exact ⟨contact_mem hl (left_mem_segment ..),fun p hp =>
      hl.2.2.1 p (subset_convexHull ℝ _ hp)⟩

private def heightKey (x : ℝ) := 1+x^2

private def tangentPoint {m : ℕ} (x : Fin m → ℝ) (i : Fin m) : Point :=
  (-(heightKey (x i))^2-(i.val+1),heightKey (x i))

private theorem tangentPoint_injective {m : ℕ} (x : Fin m → ℝ) :
    Function.Injective (tangentPoint x) := by
  intro i j h
  have hf := congrArg Prod.fst h
  have hs := congrArg Prod.snd h
  dsimp [tangentPoint] at hf hs
  rw [hs] at hf
  apply Fin.ext
  exact_mod_cast (by linarith : (i.val:ℝ) = j.val)

/-- For a contact point, testing a linear inequality on the ray is
equivalent to testing it on every inserted point. -/
private theorem tangent_contact_test {S : Finset Point} {q slope : ℝ} {a : Bool × Point}
    (hs : S.Nonempty) (hpos : ∀ p ∈ S, 0 < p.2) (ha : tangentOracle.valid S q a) :
    a.2.1 + slope * a.2.2 < q ↔ ∀ p ∈ S, p.1 + slope * p.2 < q := by
  obtain ⟨hm,hsupp⟩ := ha hs hpos
  constructor
  · intro h p hp
    have hp' := hpos p hp
    have ha' : 0 < a.2.2 := hull_above_axis hpos hm
    have ht := hsupp p hp
    dsimp [turn,scalarArg] at ht
    by_contra! he
    nlinarith [mul_lt_mul_of_pos_right h hp',mul_le_mul_of_nonneg_right he ha'.le]
  · intro h
    let L := LinearMap.fst ℝ ℝ ℝ + slope • LinearMap.snd ℝ ℝ ℝ
    exact (convexHull_min (t := {p : Point | L p < q}) h (convex_halfSpace_lt L.isLinear q)) hm

private def heightExpr {α : Type} (i : α) : ScalarExpr α := .offset 1 (.mul (.var i) (.var i))

private def tangentInsert {α : Type} (i : α) (tag : ℕ) : OracleCall α :=
  let h := heightExpr i
  ⟨false,.offset (-tag) (.scale (-1) (.mul h h)),h,fun _ => .always true⟩

private def queryExpr {α : Type} (i : α) (threshold : ℝ) : ScalarExpr α :=
  .offset (-threshold) (.mul (heightExpr i) (heightExpr i))

private def tangentCall {α : Type} (i : α) (threshold : ℝ) : OracleCall α :=
  let x : ScalarExpr (α ⊕ Bool) := .var (.inr false)
  let y : ScalarExpr (α ⊕ Bool) := .var (.inr true)
  let b := heightExpr (Sum.inl i : α ⊕ Bool)
  let q := queryExpr (Sum.inl i : α ⊕ Bool) threshold
  ⟨true,queryExpr i threshold,.scale 0 (.var i),
    fun _ => .test (.sub q (.add x (.mul (.scale 2 b) y))) .positive true⟩

private def separated {m : ℕ} (x : Fin m → ℝ) (b : ℝ) :=
  ∀ i, (m:ℝ)+1 < (heightKey (x i)-heightKey b)^2 + (i.val+1:ℝ)

private theorem tangent_test {α : Type} (z : α → ℝ) (k : α) {m : ℕ}
    (x : Fin m → ℝ) (hm : 0 < m) (a : Bool × Point)
    (h : tangentOracle.valid (List.ofFn (tangentPoint x)).toFinset
      ((heightKey (z k))^2 - (m+1)) a) :
    ((tangentCall k (m+1)).check a.1).accept (resultVars z a.2.1 a.2.2) = true ↔
      separated x (z k) := by
  let S := (List.ofFn (tangentPoint x)).toFinset
  have hmem (p : Point) : p ∈ S ↔ ∃ i, tangentPoint x i = p := by simp [S,List.mem_ofFn]
  have hs : S.Nonempty := ⟨_,(hmem _).2 ⟨⟨0,hm⟩,rfl⟩⟩
  have hp (p) (h : p ∈ S) : 0 < p.2 := by
    obtain ⟨i,rfl⟩ := (hmem p).1 h
    dsimp [tangentPoint,heightKey]
    positivity
  have he := tangent_contact_test (slope := 2 * heightKey (z k)) hs hp h
  have ht : ((tangentCall k (m+1)).check a.1).accept (resultVars z a.2.1 a.2.2) = true ↔
      a.2.1 + 2 * heightKey (z k) * a.2.2 < (heightKey (z k))^2-(m+1) := by
    simp [tangentCall,OracleTest.accept,ScalarExpr.value,heightExpr,queryExpr,
      heightKey,resultVars,pow_two,AlgebraicTree.Test.eval]
    constructor <;> intro hh <;> linarith
  rw [ht,he]
  constructor
  · intro hall i
    have hh := hall _ ((hmem _).2 ⟨i,rfl⟩)
    dsimp [tangentPoint] at hh
    nlinarith only [hh]
  · intro hall p hp'
    obtain ⟨i,rfl⟩ := (hmem _).1 hp'
    dsimp [tangentPoint]
    nlinarith only [hall i]

private theorem separated_ne {m : ℕ} {x : Fin m → ℝ} {b : ℝ} (h : separated x b)
    (i : Fin m) : x i ≠ b := by
  intro he
  have hh := h i
  rw [he,sub_self] at hh
  have hi : (i.val:ℝ) < m := by exact_mod_cast i.isLt
  nlinarith

/-- On the positive gap witnesses, squaring expands each separation. -/
private theorem witness_distance {n k : ℕ} (g : GapPattern n k) (i : Fin n) (j : Fin k) :
    (n:ℝ)+1 < (heightKey ((gapWitness g).1 i) - heightKey ((gapWitness g).2 j))^2 := by
  let a := (gapWitness g).1 i
  let b := (gapWitness g).2 j
  have ha : 1 ≤ a := by dsimp [a,gapWitness]; nlinarith [Nat.cast_nonneg (α := ℝ) (g i).val,Nat.cast_nonneg (α := ℝ) n,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) (g i).val)]
  have hb : 1 ≤ b := by dsimp [b,gapWitness]; nlinarith [Nat.cast_nonneg (α := ℝ) j.val,Nat.cast_nonneg (α := ℝ) n,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Nat.cast_nonneg (α := ℝ) j.val)]
  have h₁ : (n:ℝ)+1 < (a-b)^2 := by
    rcases le_or_gt (g i).val j.val with hl|hr
    · have hh : a+2*(n+1 : ℝ) ≤ b := gapWitness_left g i j hl
      nlinarith [sq_nonneg (a-b+1),Nat.cast_nonneg (α := ℝ) n]
    · have hh : b+2*(n+1 : ℝ) ≤ a := gapWitness_right g i j hr
      nlinarith [sq_nonneg (a-b-1),Nat.cast_nonneg (α := ℝ) n]
  have h₂ : 1 ≤ (a+b)^2 := by nlinarith [sq_nonneg (a+b-1)]
  have hh := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (a-b))
  change (n:ℝ)+1 < (heightKey a-heightKey b)^2
  simp only [heightKey]
  nlinarith only [hh,h₁]

private theorem tangent_depth {C : Type} {P : ExtremeProgram C} {rep}
    (H : OracleSpec tangentOracle P rep) {I q : ℕ → ℝ} {F : ℝ}
    (hb : ∀ xs ys, (tangentOracle.fresh = true → xs.Nodup) →
      (tangentOracle.kinetic = true → ys.Pairwise (· ≤ ·)) → ∀ ans v c,
      ExtremeBatch P P.empty (oracleOps tangentOracle xs ys) ans v c →
        c ≤ F*(xs.length*I xs.length + ys.length*q xs.length))
    {n k m l : ℕ} (hk : 10 ≤ k) (hm : 0 < m)
    (xs : Fin m → Fin n ⊕ Fin k) (ys : Fin l → Fin n ⊕ Fin k)
    (W : Set (Input n k)) (hW : W ⊆ DisjointInput n k) (hw : ∀ g, gapWitness g ∈ W)
    (hsem : ∀ x, ((Ykeys n k).map x).Pairwise (· < ·) →
      (inputHomeomorph n k x ∈ W ↔ ∀ j, separated (x ∘ xs) (x (ys j)))) :
    n * Real.logb 2 k / 57 ≤ (⌊F*(m*I m + l*q m)⌋₊:ℕ) +
      32*(m+l:ℝ)+2+2*k+3 := by
  let ins (i : Fin m) := tangentInsert (xs i) (i.val+1)
  let ask (j : Fin l) := tangentCall (ys j) (m+1)
  let qry (v : ℝ) := (heightKey v)^2 - (m+1)
  have hd := oracle_depth H hb hk W hW hw (List.ofFn ins) (List.ofFn ask) (32*(m+l)) (by
    rw [List.map_append,List.sum_append,Nat.mul_add]
    apply Nat.add_le_add
    · have hh := oracle_cost_map (List.finRange m) ins 32 (fun _ => by
        simp [ins,tangentInsert,heightExpr,OracleCall.cost,OracleTest.cost,ScalarExpr.cost])
      simpa [←List.ofFn_eq_map] using hh
    · have hh := oracle_cost_map (List.finRange l) ask 32 (fun _ => by
        simp [ask,tangentCall,heightExpr,queryExpr,OracleCall.cost,OracleTest.cost,ScalarExpr.cost])
      simpa [←List.ofFn_eq_map] using hh) (by
    intro x ho
    let a := x ∘ xs
    let b := x ∘ ys
    refine ⟨List.ofFn (tangentPoint a),List.ofFn (qry ∘ b),by simp,by simp,fun _ => ?_,
      by simp [tangentOracle],?_,?_⟩
    · rw [List.nodup_ofFn]
      exact tangentPoint_injective a
    · simp [oracleOps,List.map_ofFn,Function.comp_def,ins,ask,tangentInsert,tangentCall,
          heightExpr,queryExpr,OracleCall.operation,ScalarExpr.value,tangentOracle,scalarArg,
          insertOp,extremeOp,a,b,qry,heightKey,tangentPoint,pow_two,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]
    · intro pre ans hpre hans
      rw [OracleCall.accepts_split _ _ _ _ _ (by simpa using hpre) (by
        intro c hc t; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc; rfl),OracleCall.accepts_iff]
      rw [List.ofFn_eq_map (f := ask),List.forall₂_map_left_iff]
      rw [List.ofFn_eq_map (f := qry ∘ b),List.forall₂_map_left_iff] at hans
      have hall := forall₂_iff_all (T := fun j (v : Bool × Point) =>
        ((ask j).check v.1).accept (resultVars x v.2.1 v.2.2) = true)
        (fun j => separated a (b j)) hans (fun j _ v h => tangent_test x (ys j) a hm v h)
      simpa [hall,a,b,Function.comp_def] using (hsem x ho).symm)
  simpa using hd

/-- Both Section 11 bounds hold for tangent-only queries. The caller needs
only the counterclockwise contact from the public tangent answer. Every
insertion sent to the machine is fresh, including for repeated source keys. -/
theorem tangent_only_bounds {C : Type} {P : ExtremeProgram C} {rep}
    (hs : OracleSpec tangentOracle P rep) {I q : ℕ → ℝ}
    (budget : OracleBudget tangentOracle P I q) (hi : ∀ n, 1 ≤ I n) (hq : ∀ n, 1 ≤ q n) :
    (∃ A > (0:ℝ), ∀ k : ℕ, 10 ≤ k → Real.logb 2 k ≤ A*q k) ∧
    (∃ A > (0:ℝ), ∀ n : ℕ, 0 < n → max 1 (Real.logb 2 (n/q n)) ≤ A * I n) := by
  obtain ⟨F,hF,hb⟩ := budget
  constructor
  · apply oracle_query_cost 32 hF hi hq
    intro n k hk hkn
    let W : Set (Input n k) := {z | StrictMono z.2 ∧ ∀ i, separated z.2 (z.1 i)}
    apply tangent_depth hs hb hk (by omega) Sum.inr Sum.inl W
    · intro z hz
      exact ⟨hz.1,fun i j => (separated_ne (hz.2 i) j).symm⟩
    · intro g
      refine ⟨(gapWitness_mem_fresh g).1,fun i j => ?_⟩
      have hh := witness_distance g i j
      have hkn' : (k:ℝ) ≤ n := by exact_mod_cast hkn
      nlinarith only [hh,hkn',Nat.cast_nonneg (α := ℝ) j.val]
    · intro x ho
      exact and_iff_right ((ordered_Ykeys x).1 ho)
  · apply oracle_insert_cost 32 hF hi hq
    intro n k hk hkn
    let W : Set (Input n k) := {z | StrictMono z.2 ∧ ∀ j, separated z.1 (z.2 j)}
    apply tangent_depth hs hb hk (by omega) Sum.inl Sum.inr W
    · intro z hz
      exact ⟨hz.1,fun i j => separated_ne (hz.2 j) i⟩
    · intro g
      refine ⟨(gapWitness_mem_fresh g).1,fun j i => ?_⟩
      have hh := witness_distance g i j
      linarith only [hh,Nat.cast_nonneg (α := ℝ) i.val]
    · intro x ho
      exact and_iff_right ((ordered_Ykeys x).1 ho)

/-- The actual (possibly larger) answer can be decoded from the returned
machine state. Only the first coordinates of an exterior answer are
inspected by the reduction. Other output fields may occupy any registers. -/
structure TangentSpec {C : Type} (P : ExtremeProgram C) (rep : RealRAM.Config C → Finset Point → Prop)
    (decode : Bool → RealRAM.Config C → Answer) : Prop where
  empty : rep P.empty ∅
  insert : ∀ s S, rep s S → ∀ p ∉ S, ∃ b t c,
    RealRAM.Call P.code (P.start s (insertOp p)) b t c ∧ rep t (Insert.insert p S)
  tangent : ∀ s S, rep s S → ∀ q : Point, ∃ b t c,
    RealRAM.Call P.code (P.start s (extremeOp q)) b t c ∧ rep t S ∧
      ValidAnswer S (.tangent q) (decode b t) ∧
      ∀ l r, decode b t = .outside l r → P.result t = l.a

theorem TangentSpec.oracle {C : Type} {P : ExtremeProgram C} {rep decode}
    (H : TangentSpec P rep decode) :
    OracleSpec tangentOracle P (fun state S _ => rep state S) := by
  refine ⟨H.empty,?_,?_⟩
  · intro s S last hs p hf
    exact H.insert s S hs p (hf rfl)
  · intro s S last hs y _
    obtain ⟨b,t,c,hc,ht,ha,hr⟩ := H.tangent s S hs (scalarArg y)
    refine ⟨b,t,c,hc,ht,?_⟩
    intro hn hpos
    obtain ⟨hm,hsupp⟩ := validAnswer_tangentOracle ha hn hpos
    have hq : 0 < (leftContactPoint (decode b t)).2 := hull_above_axis hpos hm
    cases eqn : decode b t with
    | outside l r =>
      rw [hr _ _ eqn]
      simpa [eqn,leftContactPoint] using And.intro hm hsupp
    | _ => simp [eqn,leftContactPoint] at hq

/-- Insertion and tangent traces have the same size charges as insertion
and extreme traces. Canonical nonzero query arguments express the common
freshness condition independently of the tangent's position. -/
def ExtremeOp.tangentCalls : ExtremeOp → ExtremeOp
  | ⟨true,_⟩ => extremeOp (1,0)
  | ⟨false,p⟩ => insertOp p

def TangentAmortizedBound {C : Type} (P : ExtremeProgram C) (I q : ℕ → ℝ) : Prop :=
  ∃ B F : ℝ, 0 ≤ B ∧ 1 ≤ F ∧ ∀ ops,
    ExtremeOp.legalTrace ∅ (ops.map ExtremeOp.tangentCalls) →
    ∀ ans v c, ExtremeBatch P P.empty ops ans v c →
      c ≤ B + F*ExtremeOp.traceCharge I q ∅ (ops.map ExtremeOp.tangentCalls)

theorem TangentAmortizedBound.batch {C : Type} {P : ExtremeProgram C} {I q : ℕ → ℝ}
    (H : TangentAmortizedBound P I q) (mi : Monotone I) (mq : Monotone q)
    (hi : ∀ n, 1 ≤ I n) (hq : ∀ n, 1 ≤ q n) :
    OracleBudget tangentOracle P I q := by
  obtain ⟨B,F,hB,hF,h⟩ := H
  refine ⟨B+F,by linarith,fun xs ys fresh _ ans s c hb => ?_⟩
  let ds : List Point := ys.map (fun _ => (1,0))
  have he : (oracleOps tangentOracle xs ys).map ExtremeOp.tangentCalls =
      xs.map insertOp ++ ds.map extremeOp := by
    simp [oracleOps,tangentOracle,List.map_map,Function.comp_def,insertOp,extremeOp,
      ExtremeOp.tangentCalls,ds]
  have hd : ∀ d ∈ ds, d ≠ 0 := by
    intro d hd
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hd
    simp
  have ⟨hl,hcharge⟩ := batch_charges mi mq xs.length ∅ xs ds (fresh rfl) (by simp) hd (by simp)
  rw [show ds.length = ys.length by simp [ds]] at hcharge
  have hc := h _ (he ▸ hl) _ _ _ hb
  rw [he] at hc
  by_cases hempty : xs = [] ∧ ys = []
  · obtain ⟨rfl,rfl⟩ := hempty
    cases hb
    simp
  · have hn : 1 ≤ xs.length+ys.length := by
      by_contra! h
      exact hempty ⟨List.length_eq_zero_iff.mp (by omega),List.length_eq_zero_iff.mp (by omega)⟩
    have hsum : (1:ℝ) ≤ xs.length*I xs.length+ys.length*q xs.length := by
      have hcount : (1:ℝ) ≤ xs.length+ys.length := by exact_mod_cast hn
      nlinarith [mul_le_mul_of_nonneg_left (hi xs.length) (Nat.cast_nonneg xs.length (α := ℝ)),
        mul_le_mul_of_nonneg_left (hq xs.length) (Nat.cast_nonneg ys.length (α := ℝ))]
    nlinarith [mul_le_mul_of_nonneg_left hcharge (by linarith : 0 ≤ F),
      mul_le_mul_of_nonneg_left hsum hB]

/-- Both bounds for a public tangent-only RAM. Times are amortized over
the actual operation trace, including the fixed startup cost. -/
theorem semidynamic_tangent_lower_bound {C : Type} {P : ExtremeProgram C} {rep decode}
    (H : TangentSpec P rep decode) {I q : ℕ → ℝ} (hb : TangentAmortizedBound P I q)
    (mi : Monotone I) (mq : Monotone q) (hi : ∀ n, 1 ≤ I n) (hq : ∀ n, 1 ≤ q n) :
    (∃ A > (0:ℝ), ∀ k : ℕ, 10 ≤ k → Real.logb 2 k ≤ A*q k) ∧
    (∃ A > (0:ℝ), ∀ n : ℕ, 0 < n → max 1 (Real.logb 2 (n/q n)) ≤ A*I n) :=
  tangent_only_bounds H.oracle (hb.batch mi mq hi hq) hi hq

end DCH.Lower
