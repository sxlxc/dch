module

public import DCH.Parametric.LifetimeCoins

/-! Summing the witness work over complete insertion lifetimes. The same
line may be erased and inserted again arbitrarily often. -/

@[expose] public section
noncomputable section

namespace DCH.IntervalTree.Ledger

open Finset
open scoped Classical

def LastRanks (r : Point → ℕ) : List (ℕ × Update) → Point → ℕ
  | [] => r
  | (_,u)::xs => LastRanks (u.lifeRanks r) xs

theorem checked_concat (s : Ledger) (es fs : List Event) :
    Event.checked s (es++fs) ↔ Event.checked s es ∧ Event.checked (Event.advance s es) fs := by
  induction es generalizing s with
  | nil => simp [Event.checked,Event.advance]
  | cons e es ih => simp [Event.checked,Event.advance,ih,and_assoc]

theorem advance_concat (s : Ledger) (es fs : List Event) :
    Event.advance s (es++fs) = Event.advance (Event.advance s es) fs := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => exact ih (e.apply s)

theorem lifetime_telescope (h b : ℕ) (s : Ledger) (U : Finset Point) (r : Point → ℕ) (xs : List (ℕ × Update))
    (cap : ∀ q, r q ≤ h) (load : LoadAt s r (h/(b+1)+1)) (scheduled : LifeScheduled h r xs)
    (inside : ∀ k old B H, (k,Update.promote old B H) ∈ xs → B ⊆ U)
    (legal : Event.checked s (compile (h/(b+1)+1) xs)) :
    let stride := h/(b+1)+1
    let es := compile stride xs
    let ranks := LastRanks r xs
    (∀ p, ranks p ≤ h) ∧
    (Event.advance s es).coins.card+(es.map Event.cost).sum+rankSum U r stride ≤
      s.coins.card+rankSum U ranks stride+(b+2*stride)*deletions es := by
  let stride := h/(b+1)+1
  induction xs generalizing r s with
  | nil => simpa [LastRanks,compile,Event.advance,deletions] using cap
  | cons ku xs ih =>
    obtain ⟨k,u⟩ := ku
    have sub (old B H) (e : u = Update.promote old B H) := inside k old B H (e ▸ List.mem_cons_self)
    have nextIn (r old B H) (m : (r,Update.promote old B H) ∈ xs) := inside r old B H (List.mem_cons_of_mem _ m)
    rw [compile_cons,checked_concat] at legal
    obtain ⟨endCap,store,step⟩ := lifetime_step (stride := stride) rfl s U r k u scheduled.1 cap load sub legal.1
    let one := u.events stride k
    let rest := compile stride xs
    let next := Event.advance s one
    obtain ⟨endRanks,tail⟩ := ih next (u.lifeRanks r) endCap store scheduled.2 nextIn legal.2
    refine ⟨endRanks,?_⟩
    change next.coins.card+(one.map Event.cost).sum+rankSum U r stride ≤
      s.coins.card+rankSum U (u.lifeRanks r) stride+(b+2*stride)*deletions one at step
    change (Event.advance next rest).coins.card+(rest.map Event.cost).sum+rankSum U (u.lifeRanks r) stride ≤
      next.coins.card+rankSum U (LastRanks (u.lifeRanks r) xs) stride+(b+2*stride)*deletions rest at tail
    change (Event.advance s (one++rest)).coins.card+((one++rest).map Event.cost).sum+rankSum U r stride ≤
      s.coins.card+rankSum U (LastRanks (u.lifeRanks r) xs) stride+(b+2*stride)*deletions (one++rest)
    rw [advance_concat,List.map_append,List.sum_append]
    have count : deletions (one++rest) = deletions one + deletions rest := by simp [deletions]
    rw [count,Nat.mul_add]
    change (Event.advance next rest).coins.card + _ + _ ≤ _
    omega

/-- The additional deletion allowance permits reuse of the same real
coordinate without retaining the erased line's rank. Since there are at
most N deletions in an epoch of N insertions, the resulting bound is
O(N b + d (1+h/(b+1))). -/
theorem lifetime_forced (h b : ℕ) (U : Finset Point) (xs : List (ℕ × Update))
    (scheduled : LifeScheduled h (fun _ => 0) xs)
    (inside : ∀ k old B H, (k,Update.promote old B H) ∈ xs → B ⊆ U)
    (legal : Event.checked ⟨∅,∅⟩ (compile (h/(b+1)+1) xs)) :
    let stride := h/(b+1)+1
    let es := compile stride xs
    (es.map Event.cost).sum ≤ (U.card+deletions es)*b + 2*stride*deletions es := by
  let stride := h/(b+1)+1
  let r := LastRanks (fun _ => 0) xs
  let es := compile stride xs
  obtain ⟨cap,cost⟩ := lifetime_telescope h b ⟨∅,∅⟩ U (fun _ => 0) xs (by simp)
    (fun q => by simp [column]) scheduled inside legal
  have small (p : Point) : r p / stride ≤ b := by
    have pos : 0<stride := Nat.succ_pos _
    have high : h < (b+1)*stride := by simpa [stride,Nat.mul_comm] using Nat.lt_mul_div_succ h (Nat.succ_pos b)
    have d := (Nat.div_lt_iff_lt_mul pos).mpr ((cap p).trans_lt high)
    change r p / stride < b+1 at d
    omega
  have bank : rankSum U r stride ≤ U.card*b := by
    simpa [rankSum] using sum_le_sum (s := U) (fun p _ => small p)
  change _+_+rankSum U (fun _ => 0) stride ≤ (∅ : Finset Point).card+rankSum U r stride+(b+2*stride)*deletions es at cost
  simp only [rankSum,Nat.zero_div,sum_const_zero,card_empty,add_zero,zero_add] at cost
  change (es.map Event.cost).sum ≤ (U.card+deletions es)*b + 2*stride*deletions es
  change (Event.advance ⟨∅,∅⟩ es).coins.card+(es.map Event.cost).sum ≤ _ at cost
  change ∑ p ∈ U, r p/stride ≤ _ at bank
  nlinarith

end DCH.IntervalTree.Ledger
