module

public import DCH.Rebuild
import Mathlib.Tactic

/-! Parameter calculations for the barrier credits and the two rounds of
Theorem 8. Integer logarithms are rounded up and bounded away from zero. -/

@[expose] public section
namespace DCH.Parametric

/-- Bound the charge split between insertion and forced secondary deletion,
including both endpoint choices of the barrier count. -/
theorem barrier_budget (h L F : ℕ) (hh : h ≤ L) (hF : 0 < F) :
    let b := min h (L/F)
    b * F ≤ L ∧ F * (1 + h/(b+1)) ≤ 2 * (F^2 + L) := by
  dsimp only
  have h₁ := Nat.div_mul_le_self L F
  have h₂ : min h (L / F) * F ≤ L :=
    (Nat.mul_le_mul_right F (min_le_right ..)).trans h₁
  refine ⟨h₂,?_⟩
  have bound : h / (min h (L/F) + 1) ≤ F := by
    by_cases he : h ≤ L/F
    · rw [min_eq_left he, Nat.div_eq_of_lt (by omega)]
      omega
    · rw [min_eq_right (le_of_not_ge he)]
      have hn : L < (L/F+1)*F := by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ L hF
      have hl : h / (L/F+1) < F := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (by simpa [Nat.mul_comm] using hh.trans_lt hn)
      exact hl.le
  have hcost := Nat.mul_le_mul_left F (Nat.add_le_add_left bound 1)
  nlinarith

/-- Secondary historical cap used in Theorem 8. -/
def secondaryCap (n : ℕ) := (logBudget n)^4

/-- The recurrence in Theorem 8 applied to a deletion budget. -/
def boost (D : ℕ → ℕ) (n : ℕ) := (D (secondaryCap n))^2 + logBudget n

/-- Smaller logarithms arising on a secondary, with absolute constants. -/
theorem logBudget_power (n k : ℕ) : logBudget (n^k) ≤ 2 + k * logBudget n := by
  have h : n ≤ 2^Nat.clog 2 (n+1) := (Nat.le_succ n).trans (Nat.le_pow_clog (by decide) _)
  have hh := Nat.pow_le_pow_left h k
  have hp : 0 < 2^(Nat.clog 2 (n+1)*k) := by positivity
  rw [← pow_mul] at hh
  have hcl := Nat.clog_le_of_le_pow (b := 2) (x := n^k+1) (y := Nat.clog 2 (n+1)*k+1)
    (by rw [pow_succ]; omega)
  unfold logBudget
  nlinarith [Nat.mul_comm k (Nat.clog 2 (n+1))]

/-- A fixed power of a logarithm is linear-bounded, with an explicit
constant obtained from the doubling regime of the binary logarithm. -/
theorem logBudget_pow_le_linear (k : ℕ) :
    ∃ C : ℕ, ∀ n : ℕ, (logBudget n)^k ≤ C * (n+1) := by
  let K := 2^(k+2)
  let C := (K+2)^k
  have grow (x : ℕ) (hx : 2^k ≤ x) : (x+1)^k ≤ 2*x^k := by
    by_cases hx0 : x = 0
    · have : 0 < 2^k := by positivity
      omega
    cases k with
    | zero => simp
    | succ j =>
      have shape : ∀ d : ℕ, (x+1)^(d+1) ≤ x^(d+1) + (2^(d+1)-1)*x^d := by
        intro d
        induction d with
        | zero => simp
        | succ d ih =>
          have z : 1 ≤ x := by omega
          have hpow : x^d ≤ x^d * x := Nat.le_mul_of_pos_right _ z
          have hq : 0 < 2^(d+1) := by positivity
          have hz : 2^(d+1)-1+1 = 2^(d+1) := by omega
          have hd := Nat.mul_le_mul_right (x+1) ih
          rw [pow_succ (_ : ℕ) (d+1)]
          refine hd.trans ?_
          rw [pow_succ x (d+1),pow_succ x d,pow_succ 2 (d+1)]
          have hz₂ : 2^(d+1)*2-1 = (2^(d+1)-1)*2+1 := by omega
          rw [hz₂]
          nlinarith [Nat.mul_le_mul_left (2^(d+1)-1) hpow,
            congrArg (fun a => a*(x^d*x)) hz]
      have hb : (2^(j+1)-1)*x^j ≤ x*x^j := Nat.mul_le_mul_right _ (by omega)
      exact (shape j).trans (by rw [pow_succ]; nlinarith)
  have step : ∀ m : ℕ, (m+2)^k ≤ C * 2^m := by
    intro m
    induction m with
    | zero =>
      dsimp [C]
      simp only [mul_one]
      exact Nat.pow_le_pow_left (show 2 ≤ K+2 from Nat.le_add_left _ _) _
    | succ m ih =>
      by_cases hs : m+1 ≤ K
      · exact (Nat.pow_le_pow_left (by omega : m+1+2 ≤ K+2) k).trans
          (Nat.le_mul_of_pos_right _ (by positivity))
      · have hk : 2^k ≤ K := by dsimp [K]; rw [pow_add]; omega
        have hg := grow (m+2) (by omega)
        rw [pow_succ]
        convert hg.trans (Nat.mul_le_mul_left 2 ih) using 1; ring
  refine ⟨2*C,fun n => ?_⟩
  have hc : Nat.clog 2 (n+1) ≤ Nat.log 2 (n+1) + 1 := by
    apply Nat.clog_le_of_le_pow
    exact (Nat.lt_pow_succ_log_self (by decide) _).le
  have hs := Nat.pow_le_pow_left (by unfold logBudget; omega : logBudget n ≤ Nat.log 2 (n+1)+2) k
  have hw := step (Nat.log 2 (n+1))
  have hf := Nat.mul_le_mul_left C (Nat.pow_log_le_self 2 (by omega : n+1 ≠ 0))
  nlinarith [hs.trans (hw.trans hf)]

/-- The first round applied to rebuilding by repeated insertions has deletion
cost at most a constant times the ninth power of the logarithmic budget. -/
theorem first_round_bound :
    ∃ C : ℕ, ∀ n, boost (fun m => m*logBudget m) n ≤ C * logBudget n ^ 9 := by
  obtain ⟨C,hC⟩ := logBudget_pow_le_linear 2
  refine ⟨72*C+1, fun n => ?_⟩
  let L := logBudget n
  have hpos : 1 ≤ L := Nat.le_add_right 1 _
  have hp' : 1 ≤ logBudget L := Nat.le_add_right 1 _
  have hk := logBudget_power L 4
  have hk' : logBudget (L^4) ≤ 6*logBudget L := by omega
  have hs := Nat.pow_le_pow_left hk' 2
  have hs' : logBudget (L^4)^2 ≤ 72*C*L := by
    calc
      _ ≤ (6*logBudget L)^2 := hs
      _ = 36*logBudget L^2 := by ring
      _ ≤ 36*(C*(L+1)) := Nat.mul_le_mul_left _ (hC L)
      _ ≤ 72*C*L := by nlinarith [Nat.mul_le_mul_left C hpos]
  change (L^4 * logBudget (L^4))^2 + L ≤ (72*C+1)*L^9
  have hp : L ≤ L^9 := by simpa using Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 1 ≤ 9)
  nlinarith [Nat.mul_le_mul_left (L^8) hs']

/-- Once a secondary has polylogarithmic deletion, one more bootstrap
gives linear-in-logarithm deletion at the outer level. -/
theorem second_round_bound {D : ℕ → ℕ} {C k : ℕ} (h : ∀ m, D m ≤ C * logBudget m^k) :
    ∃ K : ℕ, ∀ n, boost D n ≤ K * logBudget n := by
  obtain ⟨A,hA⟩ := logBudget_pow_le_linear (k*2)
  refine ⟨2*C^2 * 6^(k*2)*A+1,fun n => ?_⟩
  let L := logBudget n
  have hpos : 1 ≤ L := Nat.le_add_right 1 _
  have hlog : 1 ≤ logBudget L := Nat.le_add_right 1 _
  have hk := logBudget_power L 4
  have step : D (L^4) ≤ C * ((6 * logBudget L)^k) :=
    (h _).trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by omega : logBudget (L^4) ≤ _) k))
  have hs := Nat.pow_le_pow_left step 2
  rw [mul_pow, ← pow_mul, mul_pow] at hs
  have hh := Nat.mul_le_mul_left (C^2 * 6^(k*2)) (hA L)
  have hh' := Nat.mul_le_mul_left (C^2 * 6^(k*2)*A) hpos
  change D (L^4)^2 + L ≤ _ * L
  nlinarith

end DCH.Parametric
