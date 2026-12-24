module

public import DCH.Kinetic.Primary

/-! The insertion-only upper-chain operations needed at the base of the
kinetic bootstrap. Seeking returns the right-active line with its exact
finite or infinite expiration. The chain may discard hidden inputs. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean Tournament

structure Incremental (K : Type) where
  rep : K → Finset Point → Prop
  empty : K
  insert : K → Point → TimeM ℕ K
  seek : K → ℝ → TimeM ℕ (Option Record)
  potential : K → Finset Point → ℕ
  space : K → ℕ
  factor : ℕ
  empty_rep : rep empty ∅
  empty_credit : potential empty ∅ = 0
  space_bound : ∀ {s S}, rep s S → space s ≤ factor*(S.card+1)
  insert_ok : ∀ {s S}, rep s S → ∀ a ∉ S,
    let z := insert s a
    rep z.ret (Insert.insert a S) ∧ z.time + potential z.ret (Insert.insert a S) ≤
      potential s S + factor*logBudget (S.card+1)
  seek_ok : ∀ {s S}, rep s S → ∀ t,
    SeekOK S t (seek s t).ret ∧ (seek s t).time ≤ factor*logBudget S.card

end DCH.Kinetic
