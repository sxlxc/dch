module

public import DCH.Splitter.ProtectedSlice
import Mathlib.Tactic

/-! When one real color class is empty at an open equality guard, the
two end probes of the very first round decide the entire query. -/

@[expose] public section
namespace DCH.OracleArray
open ProtectedSearch
variable {n : ℕ} {c : ProtectedColoring n}

theorem start_rounds (f : Oracle c) (one : c.redEnd.val=0 ∨ c.beforeBlue.val=n) :
    ((State.start c).query f).rounds=1 := by
  have noL : probe f.read 0 ≠ .left := by simp [probe,f.correct,ProtectedColoring.inspect]; split_ifs <;> simp
  have positive (h : probe f.read 0=.right) : 0<n := by
    have at0 := f.test (Valid.mk (c:=c) (lo:=0) (hi:=n) (by omega) (by omega) (by omega) (by have := c.redEnd.isLt; omega))
      (j:=0) le_rfl (Nat.zero_le n)
    rw [h] at at0
    exact at0.1
  have no (h : probe f.read 0=.right) : probe f.read n ≠ .left ∧ probe f.read n ≠ .right := by
    obtain r|b := one
    · simp [probe,f.correct,ProtectedColoring.inspect,r] at h
      split at h <;> simp_all
    · have top : n+1>c.redEnd.val := c.redEnd.isLt
      simp [probe,f.correct,ProtectedColoring.inspect,b,show ¬n+1≤c.redEnd.val from top.not_ge]
      split <;> simp_all
  rw [State.query]
  have term : ∀ {t inc dec}, State.step f (State.start c) ≠ .next t inc dec := by
    intro t inc dec
    unfold State.start State.step
    dsimp only
    split
    · simp
    · simp
    · rename_i h; exact (noL (by simpa using h)).elim
    · rename_i h
      have first : probe f.read 0=.right := by simpa using h
      have pos := positive first
      split
      · simp
      · simp
      · rename_i eq; exact ((no first).2 (by simpa [Nat.max_eq_right pos] using eq)).elim
      · rename_i eq; exact ((no first).1 (by simpa [Nat.max_eq_right pos] using eq)).elim
  split <;> first | rfl | exact (term (by assumption)).elim

end DCH.OracleArray
