module

public import DCH.Machine
import Mathlib.Tactic

/-! §3.3. Current-size epochs: the accounting includes the rebuild on the
triggering deletion. Sizes count seeded lines as insertions of the new epoch. -/

@[expose] public section

namespace DCH.Rebuild

theorem logBudget_mono : Monotone logBudget :=
  fun _ _ h => Nat.add_le_add_left (Nat.clog_monotone 2 (Nat.add_le_add_right h 1)) 1

theorem logBudget_twice {n m : ℕ} (h : m ≤ 2*n+1) :
    logBudget m ≤ logBudget n + 1 := by
  have hp := Nat.le_pow_clog (b := 2) (by decide) (n+1)
  have hm : m+1 ≤ 2^(Nat.clog 2 (n+1)+1) := by rw [pow_succ]; omega
  have := Nat.clog_le_of_le_pow hm
  unfold logBudget
  omega

structure Epoch where
  history : ℕ
  live : ℕ
  subset : live ≤ history
  density : history ≤ 2 * live

def Epoch.insert (s : Epoch) : Epoch :=
  ⟨s.history+1,s.live+1,Nat.succ_le_succ s.subset, by have := s.density; omega⟩

def Epoch.rebuildDue (s : Epoch) : Prop := 2 * (s.live-1) ≤ s.history

instance (s : Epoch) : Decidable s.rebuildDue := inferInstanceAs (Decidable (_ ≤ _))

def Epoch.delete (s : Epoch) : Epoch :=
  let live := s.live-1
  if h : s.rebuildDue then ⟨live,live,le_rfl,by omega⟩ else
    ⟨s.history,live,le_trans (Nat.sub_le ..) s.subset,by simpa [rebuildDue,live] using (le_of_lt (lt_of_not_ge h))⟩

/-- Prefix integral of the current-size logarithmic budgets. -/
def bank : ℕ → ℕ
  | 0 => 0
  | n+1 => bank n + logBudget (n+1)

theorem bank_mono : Monotone bank := monotone_nat_of_le_succ fun n => by simp [bank]

theorem bank_saved (a d : ℕ) : bank a + d * logBudget a ≤ bank (a+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := logBudget_mono (show a ≤ a+d+1 by omega)
    rw [Nat.succ_mul]
    change _ ≤ bank (a+d) + logBudget (a+d+1)
    omega

def Epoch.potential (s : Epoch) := bank s.history - bank s.live

/-- Each retained entry of a rebuild costs one insertion budget at the final
size. The empty rebuild is paid by the fixed deletion charge. -/
def Epoch.rebuildCost (s : Epoch) :=
  if s.rebuildDue then (s.live-1) * logBudget (s.live-1) else 0

theorem insert_credit (s : Epoch) :
    s.insert.potential ≤ s.potential + logBudget s.live + 1 := by
  have hb := bank_mono s.subset
  have h := logBudget_twice (n := s.live) (m := s.history+1) (by have := s.density; omega)
  simp only [Epoch.insert, Epoch.potential, bank]
  omega

theorem delete_credit (s : Epoch) (hn : 0 < s.live) :
    s.rebuildCost + s.delete.potential ≤ s.potential + logBudget s.live := by
  have hb := bank_mono s.subset
  have he : bank s.live = bank (s.live-1) + logBudget s.live := by
    cases hs : s.live with
    | zero => omega
    | succ n => rfl
  by_cases hd : s.rebuildDue
  · let m := s.live - 1
    have h : m + m ≤ s.history := by simpa [m, Epoch.rebuildDue, two_mul] using hd
    have hp := (bank_saved m m).trans (bank_mono h)
    simp only [Epoch.rebuildCost, Epoch.delete, ite_eq_left hd, dite_eq_left hd, Epoch.potential, Nat.sub_self,
      Nat.add_zero]
    dsimp [m] at hp
    omega
  · simp only [Epoch.rebuildCost, Epoch.delete, ite_eq_right hd, dite_eq_right hd, Epoch.potential, Nat.zero_add]
    omega

/-- The cumulative insertion parameter of the underlying structure fits its
current-size space and time budgets at every completed update. -/
theorem history_bounds (s : Epoch) :
    s.history ≤ 2*s.live ∧ logBudget s.history ≤ logBudget s.live+1 :=
  ⟨s.density,logBudget_twice (by have := s.density; omega)⟩

theorem rebuild_peak (s : Epoch) : s.history + (s.live-1) ≤ 3*s.live := by
  have := s.density
  omega

end DCH.Rebuild
