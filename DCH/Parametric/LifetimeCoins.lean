module

public import DCH.IntervalTree.WitnessTrace

/-! The barrier account for freely reusable geometric coordinates. Erasing
a line clears its witness column. A later insertion of the same input
starts a new rank-zero lifetime, with its own barrier allowance. -/

@[expose] public section
noncomputable section

namespace DCH.IntervalTree.Ledger

open Finset
open scoped Classical

def Update.lifeRanks (u : Update) (r : Point → ℕ) : Point → ℕ :=
  match u with
  | .remove p => Function.update r p 0
  | _ => u.ranks r

def LifeScheduled (h : ℕ) (r : Point → ℕ) : List (ℕ × Update) → Prop
  | [] => True
  | (k,u)::xs => u.valid r h k ∧ LifeScheduled h (u.lifeRanks r) xs

def LoadAt (s : Ledger) (r : Point → ℕ) (stride : ℕ) :=
  ∀ p, (s.column p).card ≤ 2*(r p % stride)

def rankSum (U : Finset Point) (r : Point → ℕ) (stride : ℕ) := ∑ p ∈ U, r p / stride

theorem barrier_increment (n k : ℕ) (pos : 0 < k) :
    (n+1)/k = n/k + (if (n+1)%k=0 then 1 else 0) ∧
    ((n+1)%k ≠ 0 → (n+1)%k = n%k+1) := by
  have decomp := Nat.mod_add_div n k
  have lt := Nat.mod_lt n pos
  by_cases last : n%k+1 = k
  · have eq : n+1 = k*(n/k+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    simp [eq,pos.ne']
  · have eq : n+1 = n%k+1+k*(n/k) := by omega
    have bound : n%k+1 < k := by omega
    simp [eq,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ pos,Nat.mod_eq_of_lt bound,Nat.div_eq_of_lt bound]

theorem promotion_sum (r : Point → ℕ) (U B : Finset Point) (incl : B ⊆ U) (k stride : ℕ) (pos : 0 < stride)
    (same : ∀ p ∈ B, r p+1=k) :
    rankSum U (fun p => r p+(if p ∈ B then 1 else 0)) stride =
      rankSum U r stride + (if k%stride=0 then B.card else 0) := by
  have value (p : Point) : (r p+(if p ∈ B then 1 else 0))/stride =
      r p/stride + (if p ∈ B ∧ k%stride=0 then 1 else 0) := by
    by_cases m : p ∈ B
    · simpa [m,←same _ m] using (barrier_increment (r p) stride pos).1
    · simp [m]
  unfold rankSum
  simp only [value,sum_add_distrib]
  by_cases barrier : k%stride = 0
  · simp [barrier,inter_eq_right.mpr incl]
  · simp [barrier]

theorem reset_sum (r : Point → ℕ) (U : Finset Point) (p : Point) (stride : ℕ) :
    rankSum U r stride ≤ rankSum U (Function.update r p 0) stride + r p / stride := by
  classical
  have per (q : Point) : r q/stride ≤ Function.update r p 0 q/stride + (if q=p then r p/stride else 0) := by
    by_cases eq : q=p <;> simp [eq,Function.update_of_ne]
  calc
    rankSum U r stride ≤ ∑ q ∈ U, (Function.update r p 0 q/stride + (if q=p then r p/stride else 0)) :=
      sum_le_sum fun q _ => per q
    _ ≤ _ := by rw [sum_add_distrib]; simp [rankSum]; split <;> simp

theorem lifetime_step {h b} (stride_eq : stride = h/(b+1)+1) (s : Ledger) (U : Finset Point)
    (r : Point → ℕ) (rank : ℕ) (u : Update) (valid : u.valid r h rank) (cap : ∀ q, r q ≤ h)
    (load : LoadAt s r stride)
    (inside : ∀ old B H, u = .promote old B H → B ⊆ U)
    (enabled : Event.checked s (u.events stride rank)) :
    let es := u.events stride rank
    let next := Event.advance s es
    (∀ q, u.lifeRanks r q ≤ h) ∧ LoadAt next (u.lifeRanks r) stride ∧
      next.coins.card+(es.map Event.cost).sum+rankSum U r stride ≤
        s.coins.card+rankSum U (u.lifeRanks r) stride+(b+2*stride)*deletions es := by
  have pos : 0 < stride := stride_eq ▸ Nat.succ_pos _
  have ratio (p : Point) : r p/stride ≤ b := by
    have high : h < (b+1)*stride := by simpa [stride_eq,Nat.mul_comm] using Nat.lt_mul_div_succ h (Nat.succ_pos b)
    have bound := (Nat.div_lt_iff_lt_mul pos).mpr ((cap p).trans_lt high)
    omega
  cases u with
  | force q =>
    have legal : q ∈ s.coins := enabled.1
    refine ⟨cap,?_,?_⟩
    · intro p
      exact (Event.forced q).load s p _ trivial (load p)
    · have paid := card_erase_add_one legal
      change (s.coins.erase q).card+1+rankSum U r stride ≤ s.coins.card+rankSum U r stride+(b+2*stride)*0
      omega
  | remove q =>
    have cost := erase_coins s q
    have visits := load q
    have age := Nat.mod_lt (r q) pos
    have shift := reset_sum r U q stride
    refine ⟨?_,?_,?_⟩
    · intro p; by_cases eq : p=q <;> simp [Update.lifeRanks,eq,Function.update_of_ne,cap]
    · intro p
      by_cases eq : p=q
      · subst p
        have empty : (s.eraseWitness q).column q = ∅ := by ext; simp [eraseWitness]
        simp [Update.events,Event.advance,Event.apply,Update.lifeRanks,empty]
      · have before := (Event.erase q).load s p _ trivial (load p)
        simpa [Update.events,Event.advance,Update.lifeRanks,Function.update_of_ne eq,Event.age] using before
    · simp only [Update.events,Event.advance,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Event.cost,zero_add,Event.apply,Update.lifeRanks]
      have count : deletions [Event.erase q] = 1 := rfl
      rw [count,Nat.mul_one]
      have := ratio q
      omega
  | promote old B H =>
    obtain ⟨nd,covered,members⟩ := valid
    have same (p) (hp : p ∈ B) := (members p hp).1
    have endCap (p : Point) : r p + (if p ∈ B then 1 else 0) ≤ h := by
      by_cases mem : p ∈ B
      · simpa [mem,same _ mem] using (members _ mem).2
      · simpa [mem] using cap p
    have inc := promotion_sum r U B (inside _ _ _ rfl) rank stride pos same
    let first := s.promote old H
    have bound (p) := (Event.promote old B H).load s p _ ⟨nd,covered⟩ (load p)
    refine ⟨endCap,?_,?_⟩
    · intro p
      by_cases bar : rank%stride=0
      · by_cases mem : p ∈ B
        · simp [Update.events,bar,Event.advance,Event.apply,Update.lifeRanks,Update.ranks,barrier_zero _ mem]
        · have one := (Event.barrier B).load first p (r p%stride) trivial
            (by simpa [first,Event.apply,Event.age,mem] using bound p)
          simpa [Update.events,bar,Event.advance,Update.lifeRanks,Update.ranks,Event.age,Event.apply,mem,first] using one
      · by_cases mem : p ∈ B
        · have step := (barrier_increment (r p) stride pos).2 (by rwa [same _ mem])
          simpa [Update.events,bar,Event.advance,Update.lifeRanks,Update.ranks,Event.age,mem,step] using bound p
        · simpa [Update.events,bar,Event.advance,Update.lifeRanks,Update.ranks,Event.age,mem] using bound p
    · by_cases bar : rank%stride=0
      · simp only [bar,ite_true] at inc
        have bank : (first.barrier B).coins.card ≤ s.coins.card+B.card := card_union_le ..
        simp only [Update.events,bar,ite_true,Event.advance,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Event.cost]
        change (first.barrier B).coins.card + (0+(0+0)) + rankSum U r stride ≤
          s.coins.card + rankSum U (fun p => r p+(if p ∈ B then 1 else 0)) stride + (b+2*stride)*0
        omega
      · simp only [bar,ite_false,add_zero] at inc
        simp only [Update.events,bar,ite_false,Event.advance,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Event.cost]
        change s.coins.card+(0+0)+rankSum U r stride ≤
          s.coins.card+rankSum U (fun p => r p+(if p ∈ B then 1 else 0)) stride+(b+2*stride)*0
        omega

end DCH.IntervalTree.Ledger
