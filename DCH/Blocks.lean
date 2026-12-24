module

public import DCH.Rebuild
import Mathlib.Tactic

/-! Rank promotions in the logarithmic method of §§3.3–3.6. An empty
block keeps its historical weight after deletions, so every carry can be
accounted for using only the insertion count of its epoch. -/

@[expose] public section
namespace DCH.Blocks

/-- Number of blocks at each rank; keys/deletion marks live in the blocks. -/
def weight (g : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: ranks => c + g * weight g ranks

def addSingleton (g : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | c :: ranks => if c+1 < g then (c+1) :: ranks else 0 :: addSingleton g ranks

def normalized (g : ℕ) (ranks : List ℕ) : Prop := ∀ c ∈ ranks, c < g

theorem addSingleton_spec {g : ℕ} (hg : 2 ≤ g) (ranks : List ℕ) (h : normalized g ranks) :
    normalized g (addSingleton g ranks) ∧ weight g (addSingleton g ranks) = weight g ranks + 1 := by
  induction ranks with
  | nil => simp [addSingleton, normalized, weight]; omega
  | cons c rs ih =>
    have htail : normalized g rs := fun d hd => h d (List.mem_cons_of_mem _ hd)
    obtain ⟨hn, hw⟩ := ih htail
    have hc := h c (List.mem_cons_self ..)
    simp only [addSingleton]
    split
    next hlt =>
      exact ⟨by simpa [normalized] using And.intro hlt htail, by simp [weight]; omega⟩
    next hge =>
      refine ⟨by simpa [normalized] using And.intro (show 0 < g by omega) hn,?_⟩
      simp [weight,hw,Nat.mul_add]
      omega

/-- The rank list built from s seeded lines followed by N−s insertions. -/
def schedule (g : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => addSingleton g (schedule g n)

theorem schedule_spec {g : ℕ} (hg : 2 ≤ g) (n : ℕ) :
    normalized g (schedule g n) ∧ weight g (schedule g n) = n := by
  induction n with
  | zero => simp [schedule,normalized,weight]
  | succ n ih =>
    have h := addSingleton_spec hg _ ih.1
    exact ⟨h.1,by simpa [ih.2, schedule] using h.2⟩

private theorem carry_width {g : ℕ} (rs : List ℕ) (hn : normalized g rs) :
    (addSingleton g rs).length = rs.length ∨
      (addSingleton g rs).length = rs.length + 1 ∧ weight g rs + 1 = g^rs.length := by
  induction rs with
  | nil => simp [addSingleton,weight]
  | cons c rs ih =>
    specialize ih (fun x hx => hn x (List.mem_cons_of_mem _ hx))
    have hc := hn c (List.mem_cons_self ..)
    unfold addSingleton
    split
    · simp
    next hge =>
      rcases ih with hs | ⟨hs,hw⟩
      · left; simp [hs]
      · right
        refine ⟨by simp [hs],?_⟩
        rw [List.length_cons,pow_succ,← hw]
        simp only [weight, Nat.add_mul, Nat.one_mul, Nat.mul_comm (weight g rs) g]
        omega

/-- At most 1+floor(log_g N) ranks, fewer than g blocks per rank. This is
the block-count part of the rank bound, including N = 0. -/
theorem rank_bound {g : ℕ} (hg : 2 ≤ g) (n : ℕ) :
    (schedule g n).length ≤ 1 + Nat.log g n ∧
    (schedule g n).sum ≤ (g-1)*(1 + Nat.log g n) := by
  have hlen : ∀ n, (schedule g n).length ≤ 1 + Nat.log g n := by
    intro N
    induction N with
    | zero => simp [schedule]
    | succ N ih =>
      have h := schedule_spec hg N
      rcases carry_width _ h.1 with hsame | ⟨hmore,hw⟩
      · rw [schedule,hsame]
        exact ih.trans (Nat.add_le_add_left (Nat.log_mono_right (by omega)) 1)
      · rw [schedule,hmore,← Nat.add_comm 1]
        apply Nat.add_le_add_left
        rw [h.2] at hw
        exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hw.ge
  refine ⟨hlen n, ?_⟩
  have hsum : ∀ rs : List ℕ, normalized g rs → rs.sum ≤ (g-1)*rs.length := by
    intro rs hn
    induction rs with
    | nil => simp
    | cons c rs ih =>
      have hc := hn c (List.mem_cons_self ..)
      have hr := ih (fun _ hx => hn _ (List.mem_cons_of_mem _ hx))
      simp [Nat.mul_add]
      omega
  exact (hsum _ (schedule_spec hg n).1).trans (Nat.mul_le_mul_left _ (hlen n))

end DCH.Blocks
