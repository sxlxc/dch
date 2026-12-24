module

public import DCH.Perturb.Online
public import DCH.Perturb.Sign
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Tactic

/-! Sparse signs for online exponents. Equal powers from repeated records
or cancelling products are combined. Work depends on the number of terms in
a predicate and is independent of the tag values and the length of the trace. -/

@[expose] public section
noncomputable section
namespace DCH.Perturb.Sparse
open Filter Set Polynomial Cslib.Algorithms.Lean
open scoped Topology Polynomial

abbrev Term := ℕ × ℝ

def polynomial : List Term → ℝ[X]
  | [] => 0
  | t :: tail => monomial t.1 t.2 + polynomial tail

def coefficient (k : ℕ) : List Term → TimeM ℕ ℝ
  | [] => ⟨0,1⟩
  | t :: tail => do
    let c ← coefficient k tail
    TimeM.tick 1
    if t.1 = k then do
      TimeM.tick 1
      return t.2+c
    else pure c

theorem coefficient_spec (k : ℕ) (L : List Term) :
    (coefficient k L).ret = (polynomial L).coeff k ∧ (coefficient k L).time ≤ 2*L.length+1 := by
  induction L with
  | nil => simp [coefficient,polynomial]
  | cons t tail ih =>
    by_cases he : t.1 = k <;> simp [coefficient,polynomial,coeff_monomial,he,ih.1] <;> omega

theorem zero_of_absent {k : ℕ} {L : List Term} (h : ∀ t ∈ L, t.1 ≠ k) :
    (polynomial L).coeff k = 0 := by
  induction L with
  | nil => simp [polynomial]
  | cons t tail ih =>
    simp only [List.forall_mem_cons] at h
    simp [polynomial,coeff_monomial,h.1,ih h.2]

def consider (t : Term) : Option Term → Option Term
  | none => some t
  | some u => if t.1 ≤ u.1 then some t else some u

def leading (L : List Term) : List Term → TimeM ℕ (Option Term)
  | [] => ⟨none,1⟩
  | t :: rest => do
    let best ← leading L rest
    let c ← coefficient t.1 L
    TimeM.tick 2
    return if c = 0 then best else consider (t.1,c) best

def Valid (P : ℝ[X]) (ts : List Term) : Option Term → Prop
  | none => ∀ u ∈ ts, P.coeff u.1 = 0
  | some (k,c) => P.coeff k = c ∧ c ≠ 0 ∧ ∀ u ∈ ts, P.coeff u.1 ≠ 0 → k ≤ u.1

theorem leading_spec (L ts : List Term) :
    Valid (polynomial L) ts (leading L ts).ret ∧ (leading L ts).time ≤ (2*L.length+3)*ts.length+1 := by
  induction ts with
  | nil => simp [leading,Valid]
  | cons t ts ih =>
    obtain ⟨correct,cost⟩ := ih
    have cc := coefficient_spec t.1 L
    refine ⟨?_,?_⟩
    · simp only [leading,TimeM.ret_bind,TimeM.ret_pure,cc.1]
      cases he : (leading L ts).ret with
      | none =>
        rw [he] at correct
        by_cases hz : (polynomial L).coeff t.1 = 0
        · simpa [hz,Valid] using And.intro hz correct
        · simp [hz,consider,Valid]
          exact fun i a hu ne => (ne (correct (i,a) hu)).elim
      | some u =>
        rw [he] at correct
        obtain ⟨ce,cn,lowest⟩ := correct
        by_cases hz : (polynomial L).coeff t.1 = 0
        · simp [hz,Valid,ce,cn]
          exact fun i a => lowest (i,a)
        · by_cases lt : t.1 ≤ u.1
          · simp [hz,consider,lt,Valid]
            exact fun i a hv ne => lt.trans (lowest (i,a) hv ne)
          · simp [hz,consider,lt,Valid,ce,cn,le_of_not_ge lt]
            exact fun i a => lowest (i,a)
    · simp [leading,TimeM.time_bind,Nat.mul_add]
      omega

def sign (L : List Term) : TimeM ℕ Ordering := do
  let term ← leading L L
  TimeM.tick 1
  return match term with
    | none => .eq
    | some (_,c) => if c < 0 then .lt else .gt

theorem sign_cost (L : List Term) : (sign L).time ≤ (2*L.length+3)*L.length+2 := by
  have h := (leading_spec L L).2
  simp [sign,TimeM.time_bind]
  omega

theorem sign_correct (L : List Term) :
    ∀ᶠ η in PositiveLimit, HasSign (sign L).ret ((polynomial L).eval η) := by
  have h := (leading_spec L L).1
  cases he : (leading L L).ret with
  | none =>
    rw [he] at h
    have zero : polynomial L = 0 := by
      ext k
      by_cases ha : ∃ t ∈ L, t.1 = k
      · obtain ⟨t,ht,rfl⟩ := ha
        simpa using h t ht
      · simpa using zero_of_absent (L := L) (k := k) (fun t ht he => ha ⟨t,ht,he⟩)
    simp [sign,he,zero,HasSign]
  | some t =>
    obtain ⟨k,c⟩ := t
    rw [he] at h
    obtain ⟨hc,hn,minimal⟩ := h
    have divides : X^k ∣ polynomial L := X_pow_dvd_iff.mpr fun j hj => by
      by_contra notZero
      have present : ∃ t ∈ L, t.1 = j := by
        by_contra! absent
        exact notZero (zero_of_absent absent)
      obtain ⟨t,ht,rfl⟩ := present
      exact hj.not_ge (minimal t ht notZero)
    obtain ⟨Q,hQ⟩ := divides
    have h₀ : Q.eval 0 = c := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      rw [hQ] at hc
      simpa only [coeff_X_pow_mul',le_refl,ite_true,Nat.sub_self] using hc
    have lim : Tendsto (fun η => Q.eval η) PositiveLimit (𝓝 c) :=
      h₀ ▸ tendsto_nhdsWithin_of_tendsto_nhds (Q.continuous.tendsto 0)
    have pos : ∀ᶠ η in PositiveLimit, 0 < η := eventually_mem_nhdsWithin
    by_cases neg : c < 0
    · filter_upwards [lim.eventually_lt_const neg,pos] with η hη hp
      simpa [sign,he,neg,HasSign,hQ] using mul_neg_of_pos_of_neg (pow_pos hp k) hη
    · have cp : 0 < c := lt_of_le_of_ne (le_of_not_gt neg) hn.symm
      filter_upwards [lim.eventually_const_lt cp,pos] with η hη hp
      simpa [sign,he,neg,HasSign,hQ] using mul_pos (pow_pos hp k) hη

end DCH.Perturb.Sparse
