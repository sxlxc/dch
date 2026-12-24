module

public import DCH.Kinetic.ForwardSpec

/-! Balanced binary joining of a full base-g bucket. Each level pays for
one join per pair and preserves the sum of the historical input weights. -/

@[expose] public section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean

variable {α : Type}

def massOf (weight : α → ℕ) (xs : List α) := (xs.map weight).sum

def pairs (join : α → α → TimeM ℕ α) : List α → TimeM ℕ (List α)
  | [] => ⟨[],0⟩
  | [x] => ⟨[x],0⟩
  | x::y::tail =>
    let z := join x y
    let more := pairs join tail
    ⟨z.ret::more.ret,z.time+more.time+1⟩

theorem pairs_len (join : α → α → TimeM ℕ α) (xs : List α) :
    (pairs join xs).ret.length = (xs.length+1)/2 := by
  match xs with
  | [] => norm_num [pairs]
  | [_] => norm_num [pairs]
  | _::_::tail => simp only [pairs,List.length_cons,pairs_len join tail]; omega

theorem pairs_mass (join : α → α → TimeM ℕ α) (w : α → ℕ)
    (mass : ∀ a b, w (join a b).ret = w a + w b) (xs : List α) :
    massOf w (pairs join xs).ret = massOf w xs := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | x::y::tail =>
    have hm := pairs_mass join w mass tail
    simpa [pairs,massOf,mass,Nat.add_assoc] using congrArg (fun z => w x + (w y + z)) hm

theorem pairs_cost (join : α → α → TimeM ℕ α) (w bank : α → ℕ) (C : ℕ)
    (budget : ∀ a b, (join a b).time + bank (join a b).ret ≤ bank a + bank b + C*(w a + w b))
    (xs : List α) : (pairs join xs).time + massOf bank (pairs join xs).ret ≤
      massOf bank xs+C*massOf w xs+xs.length := by
  match xs with
  | [] => simp [pairs,massOf]
  | [x] => simp [pairs,massOf]; omega
  | x::y::tail =>
    have ht := pairs_cost join w bank C budget tail
    have hj := budget x y
    simp only [pairs,List.length_cons,massOf,List.map_cons,List.sum_cons,Nat.mul_add] at *
    omega

def joinRounds (join : α → α → TimeM ℕ α) (xs : List α) : ℕ → TimeM ℕ (List α)
  | 0 => pure xs
  | h+1 => do let ys ← pairs join xs; joinRounds join ys h

theorem rounds_len (join : α → α → TimeM ℕ α) (p : ℕ) (xs : List α) (full : xs.length = 2^p) :
    (joinRounds join xs p).ret.length = 1 := by
  induction p generalizing xs with
  | zero => simpa [joinRounds] using full
  | succ p ih =>
    apply ih
    rw [pairs_len,full,pow_succ]; omega

theorem rounds_cost (join : α → α → TimeM ℕ α) (w bank : α → ℕ) (C : ℕ)
    (mass : ∀ a b, w (join a b).ret = w a + w b)
    (budget : ∀ a b, (join a b).time + bank (join a b).ret ≤ bank a + bank b + C*(w a + w b))
    (p : ℕ) (xs : List α) :
    let run := joinRounds join xs p
    massOf w run.ret = massOf w xs ∧ run.time + massOf bank run.ret ≤
      massOf bank xs + p*(C*massOf w xs+xs.length) := by
  induction p generalizing xs with
  | zero => simp [joinRounds]
  | succ p ih =>
    let ys := pairs join xs
    obtain ⟨hw,hc⟩ := ih ys.ret
    have hm := pairs_mass join w mass xs
    have hb := pairs_cost join w bank C budget xs
    have hl : ys.ret.length ≤ xs.length := by rw [show ys.ret.length = _ from pairs_len join xs]; omega
    rw [show massOf w ys.ret = _ from hm] at hc
    have ht := Nat.mul_le_mul_left p (Nat.add_le_add_left hl (C*massOf w xs))
    refine ⟨hw.trans hm,?_⟩
    change ys.time + (joinRounds join ys.ret p).time + _ ≤ _
    change ys.time + massOf bank ys.ret ≤ _ at hb
    simp only [Nat.succ_mul]
    change _ + massOf bank (joinRounds join ys.ret p).ret ≤ _
    omega

end DCH.Kinetic
