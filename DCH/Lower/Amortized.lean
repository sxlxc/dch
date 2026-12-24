module

public import DCH.Lower.HullBounds

/-! Transfer the batch reductions to a uniform amortized bound over every
legal interleaving of insertions and extreme queries, including startup. -/

@[expose] public section

noncomputable section

namespace DCH.Lower

def ExtremeOp.legalTrace (S : Finset Point) : List ExtremeOp → Prop
  | [] => True
  | op :: ops => op.hullOp.legal S ∧ ExtremeOp.legalTrace (op.hullOp.apply S) ops

def ExtremeOp.traceCharge (I q : ℕ → ℝ) (S : Finset Point) : List ExtremeOp → ℝ
  | [] => 0
  | op :: ops => (if op.query then q S.card else I S.card) +
      ExtremeOp.traceCharge I q (op.hullOp.apply S) ops

/-- Uniform startup and simulation constants apply once to the complete trace.
The size in each charge is the cardinality immediately before the operation. -/
def ExtremeAmortizedBound {C : Type} (P : ExtremeProgram C) (I q : ℕ → ℝ) : Prop :=
  ∃ startup factor : ℝ, 0 ≤ startup ∧ 1 ≤ factor ∧
    ∀ ops, ExtremeOp.legalTrace ∅ ops → ∀ ans s c, ExtremeBatch P P.empty ops ans s c →
      c ≤ startup + factor * ExtremeOp.traceCharge I q ∅ ops

private theorem query_charges (I q : ℕ → ℝ) (S : Finset Point) (ds : List Point)
    (hd : ∀ d ∈ ds, d ≠ 0) :
    ExtremeOp.legalTrace S (ds.map extremeOp) ∧
      ExtremeOp.traceCharge I q S (ds.map extremeOp) = ds.length * q S.card := by
  induction ds with
  | nil => simp [ExtremeOp.legalTrace,ExtremeOp.traceCharge]
  | cons d ds ih =>
    obtain ⟨hl,hc⟩ := ih (fun d' hd' => hd d' (by simp [hd']))
    refine ⟨⟨trivial,hl⟩,?_⟩
    change q S.card + ExtremeOp.traceCharge I q S (ds.map extremeOp) = _
    rw [hc,List.length_cons,Nat.cast_add,Nat.cast_one]
    ring

theorem batch_charges {I q : ℕ → ℝ} (mi : Monotone I) (mq : Monotone q)
    (n : ℕ) (S : Finset Point) (xs ds : List Point) (hx : xs.Nodup)
    (hf : ∀ p ∈ xs, p ∉ S) (hd : ∀ d ∈ ds, d ≠ 0) (hsize : S.card + xs.length ≤ n) :
    let ops := xs.map insertOp ++ ds.map extremeOp
    ExtremeOp.legalTrace S ops ∧
      ExtremeOp.traceCharge I q S ops ≤ xs.length * I n + ds.length * q n := by
  induction xs generalizing S with
  | nil =>
    obtain ⟨hl,hc⟩ := query_charges I q S ds hd
    simp only [List.map_nil,List.nil_append,List.length_nil,Nat.cast_zero,zero_mul,zero_add]
    rw [hc]
    exact ⟨hl,mul_le_mul_of_nonneg_left (mq (by simpa using hsize)) (by positivity)⟩
  | cons p xs ih =>
    have hp := hf p (by simp)
    have hxs := List.nodup_cons.mp hx
    obtain ⟨hl,hc⟩ := ih (Insert.insert p S) hxs.2 (by
      intro a ha
      simp only [Finset.mem_insert,not_or]
      exact ⟨fun e => hxs.1 (e ▸ ha),hf a (by simp [ha])⟩) (by
        rw [Finset.card_insert_of_notMem hp]; simp only [List.length_cons] at hsize; omega)
    refine ⟨⟨hp,hl⟩,?_⟩
    change I S.card + ExtremeOp.traceCharge I q (Insert.insert p S) _ ≤ _
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    have hle : S.card ≤ n := (Nat.le_add_right _ _).trans hsize
    apply (add_le_add (mi hle) hc).trans
    ring_nf
    rfl

theorem ExtremeAmortizedBound.batch {C : Type} {P : ExtremeProgram C} {I q : ℕ → ℝ}
    (h : ExtremeAmortizedBound P I q) (mi : Monotone I) (mq : Monotone q)
    (hi : ∀ n, 1 ≤ I n) (hq : ∀ n, 1 ≤ q n) : ExtremeBatchBudget P I q := by
  obtain ⟨B,F,hB,hF,h⟩ := h
  refine ⟨B+F,by linarith,fun xs ds hx hd ans s c hb => ?_⟩
  obtain ⟨hl,hc⟩ := batch_charges mi mq xs.length ∅ xs ds hx (by simp) hd (by simp)
  have hcost := (h _ hl _ _ _ hb).trans <| add_le_add_right
    (mul_le_mul_of_nonneg_left hc (show 0 ≤ F by linarith)) B
  by_cases hempty : xs = [] ∧ ds = []
  · obtain ⟨rfl,rfl⟩ := hempty
    cases hb
    simp
  · have hcount : 1 ≤ xs.length + ds.length := by
      by_contra! hh
      have hx0 : xs.length = 0 := by omega
      have hd0 : ds.length = 0 := by omega
      exact hempty ⟨List.length_eq_zero_iff.mp hx0,List.length_eq_zero_iff.mp hd0⟩
    have hcountR : 1 ≤ (xs.length:ℝ) + ds.length := by exact_mod_cast hcount
    have hone : 1 ≤ xs.length*I xs.length + ds.length*q xs.length := by
      nlinarith [mul_le_mul_of_nonneg_left (hi xs.length) (Nat.cast_nonneg xs.length (α := ℝ)),
        mul_le_mul_of_nonneg_left (hq xs.length) (Nat.cast_nonneg ds.length (α := ℝ))]
    nlinarith [mul_le_mul_of_nonneg_left hone hB]

/-- The fresh-only insertion lower bound, for actual amortized RAM costs. -/
theorem fresh_extreme_reduction {C : Type} {P : ExtremeProgram C} {rep}
    (hs : ExtremeSpec P rep) {I q : ℕ → ℝ} (h : ExtremeAmortizedBound P I q)
    (mi : Monotone I) (mq : Monotone q) (hi : ∀ n, 1 ≤ I n) (hq : ∀ n, 1 ≤ q n) :
    ∃ A > (0:ℝ), ∀ n : ℕ, 0 < n → max 1 (Real.logb 2 (n/q n)) ≤ A*I n :=
  (semidynamic_hull_batch hs (h.batch mi mq hi hq) hi hq).2

end DCH.Lower

namespace DCH

open Lower

/-- Theorem 2. Both lower bounds hold for every correct algebraic real-RAM
under a nondecreasing trace-amortized time bound from the empty set. -/
theorem semidynamicLowerBound {C : Type} {P : ExtremeProgram C} {rep}
    (hs : ExtremeSpec P rep) {I q : ℕ → ℝ} (h : ExtremeAmortizedBound P I q)
    (mi : Monotone I) (mq : Monotone q) (hi : ∀ n, 1 ≤ I n) (hq : ∀ n, 1 ≤ q n) :
    (∃ A > (0:ℝ), ∀ k : ℕ, 10 ≤ k → Real.logb 2 k ≤ A*q k) ∧
    (∃ A > (0:ℝ), ∀ n : ℕ, 0 < n → max 1 (Real.logb 2 (n/q n)) ≤ A*I n) :=
  semidynamic_hull_batch hs (h.batch mi mq hi hq) hi hq

end DCH
