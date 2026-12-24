module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! Protected interval search (Jacob–Brodal, §6.2.1).
Indices of real elements start at one. A boundary numbered `j` lies just
after element `j`. Probe locations depend only on the bracket and list length.
Only color inspections contribute to the inspection count of Lemma 19. -/

@[expose] public section

namespace DCH

/-- Red occupies indices 1 through `redEnd`, blue indices strictly above `beforeBlue`. -/
structure ProtectedColoring (n : ℕ) where
  redEnd : Fin (n + 1)
  beforeBlue : Fin (n + 1)
  deriving DecidableEq

namespace ProtectedColoring

variable {n : ℕ}

/-- Later protected intervals can only lose elements. -/
def Shrinks (old new : ProtectedColoring n) : Prop :=
  new.redEnd.val ≤ old.redEnd.val ∧ old.beforeBlue.val ≤ new.beforeBlue.val

def Uncolored (c : ProtectedColoring n) (i : ℕ) : Prop :=
  c.redEnd.val < i ∧ i ≤ c.beforeBlue.val

/-- One oracle call yields both bits. Index 0 is always red and n+1 is always blue. -/
def inspect (c : ProtectedColoring n) (i : ℕ) : Bool × Bool :=
  (decide (i ≤ c.redEnd.val), decide (c.beforeBlue.val < i))

theorem Uncolored.real {c : ProtectedColoring n} {i : ℕ} (h : c.Uncolored i) :
    0 < i ∧ i ≤ n := by
  have := c.beforeBlue.isLt
  obtain ⟨_, _⟩ := h
  omega

end ProtectedColoring

/-- Paper Lemma 18, in both directions. -/
theorem protectedSearchDirection {n i : ℕ} {old new : ProtectedColoring n}
    (h : old.Shrinks new) (hex : ∃ j, new.Uncolored j) :
    (old.inspect i = (true, false) → ∃ j ≥ i, new.Uncolored j) ∧
    (old.inspect i = (false, true) → ∃ j ≤ i, new.Uncolored j) := by
  obtain ⟨j, hj, hj'⟩ := hex
  obtain ⟨_, _⟩ := h
  simp only [ProtectedColoring.inspect, Prod.mk.injEq, decide_eq_true_eq,
    decide_eq_false_iff_not, not_lt, not_le, ProtectedColoring.Uncolored]
  exact ⟨fun _ => ⟨max i j, by omega, by omega, by omega⟩,
    fun _ => ⟨min i j, by omega, by omega, by omega⟩⟩

namespace ProtectedSearch

/-- Cumulative weights of the boundaries. Adjacent differences are larger
near each end, which gives the finger bound for the inspection strategy. -/
def edge (n i : ℕ) : ℚ :=
  1 / ((n : ℚ) + 2 - i) - 1 / ((i : ℚ) + 1)

private theorem edge_mono {n i j : ℕ} (h : i ≤ j) (hj : j ≤ n + 1) :
    edge n i ≤ edge n j := by
  have hiq : (i : ℚ) ≤ j := by exact_mod_cast h
  have hjq : (j : ℚ) ≤ (n : ℚ) + 1 := by exact_mod_cast hj
  apply sub_le_sub
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · exact one_div_le_one_div_of_le (by positivity) (by linarith)

private theorem edge_increment {n j : ℕ} (hj : j ≤ n) :
    edge n (j+1) - edge n j =
      1 / (((j : ℚ) + 1) * (j + 2)) +
      1 / (((n : ℚ) + 1 - j) * (n + 2 - j)) := by
  have hjq : (j : ℚ) ≤ n := by exact_mod_cast hj
  have h₁ : (0 : ℚ) < n + 1 - j := by linarith
  have h₂ : (0 : ℚ) < n + 2 - j := by linarith
  have h₃ : (0 : ℚ) < (j : ℚ) + 1 := by positivity
  have h₄ : (0 : ℚ) < (j : ℚ) + 2 := by positivity
  simp only [edge, Nat.cast_add, Nat.cast_one]
  rw [show (n : ℚ) + 2 - (j + 1) = n + 1 - j by ring,
      show (j : ℚ) + 1 + 1 = j + 2 by ring]
  field_simp [h₁.ne', h₂.ne', h₃.ne', h₄.ne']
  ring

/-- Select a median boundary for this interval of boundary weights.
Finding the median reads no colors. -/
def pivot (n lo hi : ℕ) : ℕ :=
  Nat.findGreatest (fun j => edge n j ≤ (edge n lo + edge n (hi+1)) / 2) hi

theorem pivot_spec {n lo hi : ℕ} (hl : lo ≤ hi) (hr : hi ≤ n) :
    let j := pivot n lo hi
    lo ≤ j ∧ j ≤ hi ∧
    2 * (edge n j - edge n lo) ≤ edge n (hi+1) - edge n lo ∧
    2 * (edge n (hi+1) - edge n (j+1)) ≤ edge n (hi+1) - edge n lo := by
  have hmono := edge_mono (n := n) (i := lo) (j := hi+1) (by omega) (by omega)
  let p := fun j => edge n j ≤ (edge n lo + edge n (hi+1)) / 2
  have hbase : p lo := by dsimp [p]; linarith
  have h := Nat.findGreatest_spec (P := p) hl hbase
  have hleft := Nat.le_findGreatest (P := p) hl hbase
  have hright := Nat.findGreatest_le (P := p) hi
  change lo ≤ Nat.findGreatest p hi ∧ _
  refine ⟨hleft, hright, ?_, ?_⟩
  · change 2 * (edge n (Nat.findGreatest p hi) - edge n lo) ≤ _
    dsimp [p] at h
    change edge n (Nat.findGreatest p hi) ≤ _ at h
    linarith
  · change 2 * (_ - edge n (Nat.findGreatest p hi + 1)) ≤ _
    by_cases he : Nat.findGreatest p hi = hi
    · rw [he]; linarith
    · have hnext := Nat.findGreatest_is_greatest (P := p)
          (n := hi) (k := Nat.findGreatest p hi + 1) (by omega) (by omega)
      change ¬ edge n (Nat.findGreatest p hi + 1) ≤ _ at hnext
      linarith

inductive Action
  | found (i : ℕ)
  | suspend
  | left
  | right
  deriving DecidableEq, Repr

/-- Inspect both neighbors of a boundary. The virtual bits can be supplied
locally for free. Charging them too gives an upper bound of two inspections. -/
def probe (inspect : ℕ → Bool × Bool) (j : ℕ) : Action :=
  let a := inspect j
  let b := inspect (j+1)
  if a = (false, false) then .found j
  else if b = (false, false) then .found (j+1)
  else if a.1 && b.2 then .suspend
  else if a.1 then .right else .left

/-- History retained between queries. The lower guard has never been blue
since it was last inspected and the upper guard's successor has never been red. -/
structure Valid {n : ℕ} (c : ProtectedColoring n) (lo hi : ℕ) : Prop where
  ordered : lo ≤ hi
  bounded : hi ≤ n
  lower : lo ≤ c.beforeBlue.val
  upper : c.redEnd.val ≤ hi

theorem Valid.shrinks {n lo hi : ℕ} {c d : ProtectedColoring n}
    (h : Valid c lo hi) (hm : c.Shrinks d) : Valid d lo hi :=
  ⟨h.ordered, h.bounded, h.lower.trans hm.2, hm.1.trans h.upper⟩

theorem probe_spec {n lo hi j : ℕ} {c : ProtectedColoring n}
    (v : Valid c lo hi) (hl : lo ≤ j) (hr : j ≤ hi) :
    match probe c.inspect j with
    | .found i => c.Uncolored i ∧ (i = j ∨ i = j+1)
    | .suspend => ∀ i, ¬ c.Uncolored i
    | .left => lo < j ∧ Valid c lo (j-1)
    | .right => j < hi ∧ Valid c (j+1) hi := by
  obtain ⟨_, _, _, _⟩ := v
  by_cases r : j ≤ c.redEnd.val <;> by_cases b : c.beforeBlue.val < j <;>
    by_cases r' : j+1 ≤ c.redEnd.val <;> by_cases b' : c.beforeBlue.val < j+1 <;>
    simp [probe, ProtectedColoring.inspect, r, b, r', b', ProtectedColoring.Uncolored] <;>
    first | omega | (constructor <;> first | omega | (constructor <;> omega))

/-- A pending round after exactly `moves` permanent bracket changes and `pauses`
suspensions. Each constructor charges a call to the executable two-element probe.
Only a suspension permits a change of colors. -/
inductive Pending {n : ℕ} :
    ProtectedColoring n → ℕ → ℕ → ℕ → ℕ → Prop
  | start (c) : Pending c 0 n 0 0
  | resume {c d lo hi moves pauses} (prev : Pending c lo hi moves pauses)
      (seen : probe c.inspect (pivot n lo hi) = .suspend) (hm : c.Shrinks d) :
      Pending d lo hi moves (pauses+1)
  | left {c lo hi moves pauses} (prev : Pending c lo hi moves pauses)
      (seen : probe c.inspect (pivot n lo hi) = .left) :
      Pending c lo (pivot n lo hi - 1) (moves+1) pauses
  | right {c lo hi moves pauses} (prev : Pending c lo hi moves pauses)
      (seen : probe c.inspect (pivot n lo hi) = .right) :
      Pending c (pivot n lo hi + 1) hi (moves+1) pauses

theorem Pending.valid {n lo hi moves pauses : ℕ} {c : ProtectedColoring n}
    (h : Pending c lo hi moves pauses) : Valid c lo hi := by
  induction h with
  | start c => exact ⟨by omega, le_rfl, Nat.zero_le _, Nat.le_of_lt_succ c.redEnd.isLt⟩
  | resume _ _ hm ih => exact ih.shrinks hm
  | left _ seen ih | right _ seen ih =>
    obtain ⟨hl, hr, _⟩ := pivot_spec ih.ordered ih.bounded
    have h := probe_spec ih hl hr
    rw [seen] at h
    exact h.2

/-- In one fixed coloring a query eventually returns an answer or a coverage
certificate. The recursive calls run the prescribed strategy on smaller intervals. -/
inductive Stops {n : ℕ} (c : ProtectedColoring n) : ℕ → ℕ → Prop
  | found {lo hi i} (h : probe c.inspect (pivot n lo hi) = .found i) : Stops c lo hi
  | suspend {lo hi} (h : probe c.inspect (pivot n lo hi) = .suspend) : Stops c lo hi
  | left {lo hi} (h : probe c.inspect (pivot n lo hi) = .left)
      (next : Stops c lo (pivot n lo hi - 1)) : Stops c lo hi
  | right {lo hi} (h : probe c.inspect (pivot n lo hi) = .right)
      (next : Stops c (pivot n lo hi + 1) hi) : Stops c lo hi

theorem query_terminates {n lo hi : ℕ} {c : ProtectedColoring n}
    (v : Valid c lo hi) : Stops c lo hi := by
  obtain ⟨hl, hr, _⟩ := pivot_spec v.ordered v.bounded
  have hs := probe_spec v hl hr
  cases h : probe c.inspect (pivot n lo hi) with
  | found => exact .found h
  | suspend => exact .suspend h
  | left =>
    rw [h] at hs
    exact .left h (query_terminates hs.2)
  | right =>
    rw [h] at hs
    exact .right h (query_terminates hs.2)
termination_by hi - lo
decreasing_by all_goals rw [h] at hs; obtain ⟨_, _⟩ := hs; omega

private theorem initial_width (n : ℕ) : edge n (n+1) - edge n 0 ≤ 2 := by
  simp only [edge, Nat.cast_add, Nat.cast_zero, Nat.cast_one, sub_zero, zero_add, div_one]
  rw [show (n : ℚ) + 2 - (n + 1) = 1 by ring, div_one]
  have : 0 ≤ 1 / ((n : ℚ) + 2) := by positivity
  have : 0 ≤ 1 / ((n : ℚ) + 1 + 1) := by positivity
  linarith

private theorem Pending.width {n lo hi moves pauses : ℕ} {c : ProtectedColoring n}
    (h : Pending c lo hi moves pauses) :
    (2 : ℚ)^moves * (edge n (hi+1) - edge n lo) ≤ 2 := by
  induction h with
  | start c => simpa using initial_width _
  | resume _ _ _ ih => exact ih
  | @left c lo hi moves pauses prev seen ih =>
    obtain ⟨hl, hr, hw, _⟩ := pivot_spec prev.valid.ordered prev.valid.bounded
    have hs := probe_spec prev.valid hl hr
    rw [seen] at hs
    obtain ⟨hj, _⟩ := hs
    rw [show pivot n lo hi - 1 + 1 = pivot n lo hi by omega, pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans ih
  | right prev _ ih =>
    obtain ⟨_, _, _, hw⟩ := pivot_spec prev.valid.ordered prev.valid.bounded
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans ih

/-- A single boundary next to the final answer has weight at least the
reciprocal square of its distance from the nearer end, up to a shift by two. -/
private theorem neighbor_weight {n j i : ℕ} (hj : j ≤ n) (h : i = j ∨ i = j+1)
    (hi : i ≤ n) :
    1 / (((min i (n+1-i) : ℕ) : ℚ) + 2)^2 ≤ edge n (j+1) - edge n j := by
  rw [edge_increment hj]
  have hjq : (j : ℚ) ≤ n := by exact_mod_cast hj
  have hx : (0 : ℚ) < n + 1 - j := by linarith
  have hy : (0 : ℚ) < n + 2 - j := by linarith
  rcases le_total i (n+1-i) with hleft | hright
  · rw [min_eq_left hleft]
    have hji : j ≤ i := by omega
    have hjiq : (j : ℚ) ≤ i := by exact_mod_cast hji
    have hden : ((j : ℚ) + 1) * (j + 2) ≤ ((i : ℚ)+2)^2 := by
      rw [pow_two]
      exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have := one_div_le_one_div_of_le (by positivity) hden
    have : 0 ≤ 1 / (((n : ℚ) + 1 - j) * (n + 2 - j)) := by positivity
    linarith
  · rw [min_eq_right hright, Nat.cast_sub (by omega : i ≤ n+1), Nat.cast_add, Nat.cast_one]
    have hij : i ≤ j+1 := by omega
    have hijq : (i : ℚ) ≤ j+1 := by exact_mod_cast hij
    have hden : ((n : ℚ) + 1 - j) * (n + 2 - j) ≤ (n + 1 - i + 2)^2 := by
      rw [pow_two]
      exact mul_le_mul (by linarith) (by linarith) hy.le (by linarith)
    have := one_div_le_one_div_of_le (by positivity) hden
    have : 0 ≤ 1 / (((j : ℚ) + 1) * (j + 2)) := by positivity
    linarith

theorem Pending.found {n lo hi moves pauses i : ℕ} {c : ProtectedColoring n}
    (h : Pending c lo hi moves pauses) (seen : probe c.inspect (pivot n lo hi) = .found i) :
    c.Uncolored i ∧ 2^moves ≤ 2 * (min i (n+1-i) + 2)^2 := by
  obtain ⟨hl, hr, _⟩ := pivot_spec h.valid.ordered h.valid.bounded
  have hs := probe_spec h.valid hl hr
  rw [seen] at hs
  obtain ⟨hfound, hneighbor⟩ := hs
  refine ⟨hfound, ?_⟩
  let d := min i (n+1-i)
  have hp := h.valid.bounded
  have hinc := neighbor_weight (hr.trans hp) hneighbor hfound.real.2
  have ha := edge_mono hl (by omega : pivot n lo hi ≤ n+1)
  have hb := edge_mono (by omega : pivot n lo hi+1 ≤ hi+1) (by omega : hi+1 ≤ n+1)
  have hw : 1 / ((d : ℚ)+2)^2 ≤ edge n (hi+1) - edge n lo := by linarith
  have hf := (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (2 : ℚ)^moves)).trans h.width
  rw [one_div, ← div_eq_mul_inv] at hf
  have hf' := (div_le_iff₀ (by positivity)).mp hf
  exact_mod_cast hf'

end ProtectedSearch

/-- Paper Lemma 19. There are two element inspections per probe, including the
final probe. Index guards outside the real list may be answered without an inspection.
Each of the counted suspensions certifies coverage by `ProtectedSearch.probe_spec`. -/
theorem protectedSearchInspections {n lo hi moves pauses i : ℕ} {c : ProtectedColoring n}
    (h : ProtectedSearch.Pending c lo hi moves pauses)
    (seen : ProtectedSearch.probe c.inspect (ProtectedSearch.pivot n lo hi) = .found i) :
    c.Uncolored i ∧
      2 * (moves + pauses + 1) ≤ 2 * pauses + 4 * (min i (n+1-i)).log2 + 14 := by
  obtain ⟨ans, hm⟩ := h.found seen
  refine ⟨ans, ?_⟩
  let d := min i (n+1-i)
  have ⟨hpos, hle⟩ := ans.real
  have hd : 0 < d := by dsimp [d]; omega
  have hpow := Nat.lt_log2_self (n := d)
  have hscale : d + 2 ≤ 3 * d := by omega
  have hs : (d+2)^2 ≤ (3 * d)^2 := Nat.pow_le_pow_left hscale 2
  have hdt : d^2 < (2^(d.log2+1))^2 := Nat.pow_lt_pow_left hpow (by decide)
  have hm' : 2^moves < 2^(2*d.log2+7) := by
    calc
      2^moves ≤ 2 * (d+2)^2 := hm
      _ ≤ 2 * (3*d)^2 := Nat.mul_le_mul_left _ hs
      _ = 18 * d^2 := by ring
      _ < 18 * (2^(d.log2+1))^2 := by omega
      _ ≤ 2^(2*d.log2+7) := by
        rw [pow_add, pow_add, mul_pow, ← pow_mul]
        rw [Nat.mul_comm d.log2 2]
        omega
  have hlog := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hm'
  change 2 * (moves + pauses + 1) ≤ 2 * pauses + 4 * d.log2 + 14
  omega

end DCH
