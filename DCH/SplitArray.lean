module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic

/-! The array-RAM implementation of the split-array in §6.1. The two-sided
doubling search handles empty outputs and keys at either extreme.
The counted units are comparisons together with their constant-size index
calculations and descriptor manipulations. -/

@[expose] public section

namespace DCH.SplitArray

/-- First component is the cut rank, second component is the number of probes. -/
abbrev SearchResult := ℕ × ℕ

def charge (cost : ℕ) (r : SearchResult) : SearchResult := (r.1, cost + r.2)

/-- Binary refinement on a dyadic bracket. The split rank is between
`base` and `base + 2^depth - 1`, inclusive. `size` is maintained
by halving rather than recomputing a power of two. -/
def bisect (key : ℕ → Bool) : ℕ → ℕ → ℕ → SearchResult
  | 0, base, _ => (base, 0)
  | d+1, base, size =>
    let half := size / 2
    let mid := base + half
    charge 1 (bisect key d (if key mid then mid else base) half)

private theorem bisect_spec {key : ℕ → Bool} {rank : ℕ}
    (spec : ∀ j, key j = true ↔ j ≤ rank) (d base : ℕ)
    (hlo : base ≤ rank) (hhi : rank < base + 2^d) :
    bisect key d base (2^d) = (rank, d) := by
  induction d generalizing base with
  | zero => simp only [pow_zero] at hhi; simp [bisect, show base = rank by omega]
  | succ d ih =>
    rw [pow_succ] at hhi ⊢
    simp only [bisect, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    split
    next h =>
      have := (spec _).mp h
      rw [ih _ (by omega) (by omega)]
      simp [charge, Nat.add_comm]
    next h =>
      have := mt (spec _).mpr h
      rw [ih _ hlo (by omega)]
      simp [charge, Nat.add_comm]

/-- The key oracle takes one-based indices, is true at 0 and false past
the last element. If a doubling probe succeeds on the right, the lower
endpoint is clamped to zero. -/
def hunt (key : ℕ → Bool) (n : ℕ) : ℕ → ℕ → ℕ → SearchResult
  | 0, depth, span => bisect key depth 0 span
  | fuel+1, depth, span =>
    if !(key span) then charge 1 (bisect key depth 0 span)
    else if key (n+1-span) then charge 2 (bisect key depth (n+1-span) span)
    else charge 2 (hunt key n fuel (depth+1) (2*span))

private theorem hunt_spec {key : ℕ → Bool} {n rank : ℕ} (hr : rank ≤ n)
    (spec : ∀ j, key j = true ↔ j ≤ rank) (fuel depth : ℕ)
    (hf : n < 2^(depth + fuel)) (hd : depth ≤ (min rank (n-rank)).log2+1) :
    let r := hunt key n fuel depth (2^depth)
    r.1 = rank ∧ r.2 + 2*depth ≤ 3*((min rank (n-rank)).log2+1) + 2 := by
  induction fuel generalizing depth with
  | zero =>
    rw [Nat.add_zero] at hf
    rw [hunt, bisect_spec spec depth 0 (by omega) (by omega)]
    simp only [true_and]
    omega
  | succ f ih =>
    simp only [hunt]
    split
    next h =>
      have hh : ¬ key (2^depth) = true := by simpa using h
      have hlt := mt (spec _).mpr hh
      rw [bisect_spec spec _ 0 (by omega) (by omega)]
      simp only [charge, true_and]
      omega
    next h =>
      have hh : key (2^depth) = true := by simpa using h
      have hlo := (spec _).mp hh
      split
      next h =>
        have := (spec _).mp h
        rw [bisect_spec spec _ _ this (by omega)]
        simp only [charge, true_and]
        omega
      next h =>
        have := mt (spec _).mpr h
        have hmin : 2^depth ≤ min rank (n-rank) := by omega
        have hnonzero : min rank (n-rank) ≠ 0 :=
          Nat.ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos depth) hmin)
        have := (Nat.le_log2 hnonzero).mpr hmin
        have hrec := ih (depth+1) (by rwa [show depth+1+f = depth+(f+1) by omega]) (by omega)
        rw [pow_succ, Nat.mul_comm (2^depth)] at hrec
        obtain ⟨hres, hcost⟩ := hrec
        exact ⟨hres, by dsimp [charge]; omega⟩

/-- Rank search over a shared array interval. Its fuel parameter never
causes work proportional to n: the code recurs only after doubling. -/
def locate (key : ℕ → Bool) (n : ℕ) : SearchResult := hunt key n (n+1) 0 1

theorem locate_spec {key : ℕ → Bool} {n rank : ℕ} (hr : rank ≤ n)
    (spec : ∀ j, key j = true ↔ j ≤ rank) :
    (locate key n).1 = rank ∧ (locate key n).2 ≤ 3*(min rank (n-rank)).log2 + 5 := by
  have h := hunt_spec hr spec (n+1) 0 (by simp only [Nat.zero_add]; exact (Nat.lt_succ_self n).trans (Nat.lt_two_pow_self (n := n+1)))
    (by omega)
  simpa [locate, Nat.mul_add] using h

end DCH.SplitArray

namespace DCH

/-- A handle to a half-open interval in a sorted backing array. Splitting shares
the backing array. The proof of global order is erased from execution. -/
structure SplitArraySpec (α : Type*) [LinearOrder α] where
  data : Array α
  sorted : ∀ (i j : Fin data.size), i < j → data[i.val] < data[j.val]
  first : ℕ
  past : ℕ
  ordered : first ≤ past
  bounded : past ≤ data.size

namespace SplitArraySpec

variable {α : Type*} [LinearOrder α]

def size (s : SplitArraySpec α) : ℕ := s.past - s.first

def build (xs : List α) (h : xs.Pairwise (· < ·)) : SplitArraySpec α where
  data := xs.toArray
  sorted i j hij := by
    simp only [List.getElem_toArray]
    exact List.pairwise_iff_getElem.mp h _ _ _ _ hij
  first := 0
  past := xs.length
  ordered := Nat.zero_le _
  bounded := by simp

def get (s : SplitArraySpec α) (i : Fin s.size) : α :=
  s.data[s.first + i.val]'(by have := s.bounded; have h := i.isLt; unfold size at h; omega)

def slice (s : SplitArraySpec α) (a b : ℕ) (h : a ≤ b) (hb : b ≤ s.size) : SplitArraySpec α where
  data := s.data
  sorted := s.sorted
  first := s.first + a
  past := s.first + b
  ordered := by omega
  bounded := by have := s.bounded; have := s.ordered; dsimp [size] at hb; omega

def minElem (s : SplitArraySpec α) (hs : 0 < s.size) : α := s.get ⟨0, hs⟩
def maxElem (s : SplitArraySpec α) (hs : 0 < s.size) : α := s.get ⟨s.size-1, by omega⟩

def deleteMin (s : SplitArraySpec α) (hs : 0 < s.size) : α × SplitArraySpec α :=
  (s.minElem hs, s.slice 1 s.size hs le_rfl)
def deleteMax (s : SplitArraySpec α) (hs : 0 < s.size) : α × SplitArraySpec α :=
  (s.maxElem hs, s.slice 0 (s.size-1) (by omega) (by omega))

/-- `key j` tests the j-th element, with one-based indexing and sentinels. -/
def key (s : SplitArraySpec α) (t : α) (j : ℕ) : Bool :=
  if j = 0 then true
  else if hj : j-1 < s.size then decide (s.get ⟨j-1,hj⟩ ≤ t)
  else false

private theorem key_down {s : SplitArraySpec α} {t : α} {i j : ℕ} (hij : i ≤ j)
    (h : s.key t j = true) : s.key t i = true := by
  by_cases hi : i = 0
  · simp [key, hi]
  by_cases he : i = j
  · simpa [he] using h
  have hj : j ≠ 0 := by omega
  have hj' : j-1 < s.size := by by_contra! hh; simp [key, hj, hh.not_gt] at h
  have hi' : i-1 < s.size := by omega
  simp [key, hi, hj, hi', hj'] at h ⊢
  unfold get at h ⊢
  have hb := s.bounded
  dsimp [size] at hi' hj'
  exact (s.sorted ⟨s.first + (i-1), by omega⟩ ⟨s.first + (j-1), by omega⟩
    (by change s.first + (i-1) < s.first + (j-1); omega)).le.trans h

/-- The number of elements at most the threshold. Only used in specifications. -/
def rank (s : SplitArraySpec α) (t : α) : ℕ := Nat.findGreatest (s.key t · = true) s.size

theorem rank_le (s : SplitArraySpec α) (t : α) : s.rank t ≤ s.size := Nat.findGreatest_le _

theorem key_spec (s : SplitArraySpec α) (t : α) (j : ℕ) :
    s.key t j = true ↔ j ≤ s.rank t := by
  constructor
  · intro h
    have hj : j ≤ s.size := by
      by_contra! hh
      have : j ≠ 0 := by omega
      have : ¬ j-1 < s.size := by omega
      simp [key, *] at h
    exact Nat.le_findGreatest hj h
  · intro h
    exact key_down h (Nat.findGreatest_spec (P := fun k => s.key t k = true) (m := 0)
      (Nat.zero_le s.size) (by simp [key]))

def search (s : SplitArraySpec α) (t : α) := SplitArray.locate (s.key t) s.size

theorem search_spec (s : SplitArraySpec α) (t : α) :
    (s.search t).1 = s.rank t ∧
    (s.search t).2 ≤ 3*(min (s.rank t) (s.size-s.rank t)).log2+5 :=
  SplitArray.locate_spec (s.rank_le t) (s.key_spec t)

/-- Return the two handles and the count of key inspections. -/
def split (s : SplitArraySpec α) (t : α) : SplitArraySpec α × SplitArraySpec α × ℕ :=
  let result := s.search t
  have hr : result.1 ≤ s.size := (s.search_spec t).1 ▸ s.rank_le t
  (s.slice 0 result.1 (by omega) hr, s.slice result.1 s.size hr le_rfl, result.2)

theorem split_sizes (s : SplitArraySpec α) (t : α) :
    (s.split t).1.size = s.rank t ∧ (s.split t).2.1.size = s.size-s.rank t := by
  simp [size, split, slice, (s.search_spec t).1]
  omega

theorem split_prefix (s : SplitArraySpec α) (t : α) (i : Fin (s.split t).1.size) :
    (s.split t).1.get i ≤ t := by
  have hr := (s.split_sizes t).1
  have hi := i.isLt
  have hk := (s.key_spec t (i+1)).2 (by omega)
  have hil : (i : ℕ) < s.size := by have := s.rank_le t; omega
  simpa [key, hil, split, slice, get] using hk

theorem split_suffix (s : SplitArraySpec α) (t : α) (i : Fin (s.split t).2.1.size) :
    t < (s.split t).2.1.get i := by
  have hr := (s.split_sizes t).2
  have hi := i.isLt
  have hil : s.rank t + (i : ℕ) < s.size := by omega
  have hk := mt (s.key_spec t (s.rank t+i+1)).1 (by omega)
  simpa [key, hil, split, slice, get, (s.search_spec t).1, Nat.add_assoc] using hk

end SplitArraySpec

namespace SplitArray

def potential (n : ℕ) := 3*(n-n.log2)

private theorem log_sum_le {a b : ℕ} (h : a ≤ b) : (a+b).log2 ≤ b.log2+1 := by
  by_cases hz : b = 0
  · have : a = 0 := by omega
    simp [hz, this]
  have hab : a+b ≤ 2*b := by omega
  have hab' : a+b ≠ 0 := by omega
  have hh := (Nat.le_log2 (by omega : 2*b ≠ 0)).mpr ((Nat.log2_self_le hab').trans hab)
  rwa [Nat.log2_two_mul hz] at hh

theorem split_credit (a b : ℕ) :
    3*(min a b).log2 + potential a + potential b ≤ potential (a+b) + 3 := by
  have := Nat.log2_le_self a
  have := Nat.log2_le_self b
  have := Nat.log2_le_self (a+b)
  rcases le_total a b with hl | hr
  · have := log_sum_le hl
    simp only [min_eq_left hl, potential]
    omega
  · have := log_sum_le hr
    rw [Nat.add_comm b a] at this
    simp only [min_eq_right hr, potential]
    omega

theorem delete_credit {n : ℕ} (h : 0 < n) : potential (n-1) ≤ potential n + 3 := by
  have hlog := log_sum_le (a := 1) (b := n-1)
  by_cases hone : n = 1
  · subst n; decide
  have h' := hlog (by omega)
  rw [show 1+(n-1) = n by omega] at h'
  have := Nat.log2_le_self n
  have := Nat.log2_le_self (n-1)
  dsimp [potential]
  omega

end SplitArray

/-- Amortized comparison bound for the array-based split. Each loop iteration
performs constant unit-cost array-RAM work. The consumed handle pays for both
output handles and at most eight additional inspections. -/
theorem splitArrayBound {α : Type*} [LinearOrder α] (s : SplitArraySpec α) (t : α) :
    let (l, r, inspections) := s.split t
    inspections + SplitArray.potential l.size + SplitArray.potential r.size ≤
      SplitArray.potential s.size + 8 := by
  change (s.search t).2 + SplitArray.potential (s.split t).1.size +
    SplitArray.potential (s.split t).2.1.size ≤ _
  rw [(s.split_sizes t).1, (s.split_sizes t).2]
  have hcost := (s.search_spec t).2
  have hpot := SplitArray.split_credit (s.rank t) (s.size-s.rank t)
  have := s.rank_le t
  rw [show s.rank t + (s.size - s.rank t) = s.size by omega] at hpot
  omega

end DCH
