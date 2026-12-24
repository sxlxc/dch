module

public import DCH.Unified.Bootstrap.Functor.Counter
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor.Counter
open PointerMachine HeapFrame Parametric Kinetic PrimaryCatalog
open Merger.Physical.BridgeCode (Script Atom ops assign)

def Given (firstRound : Bool) (s : Mem) (j : ℕ) : Prop :=
  if firstRound then j = 256 else
    ∃ i : ℕ, j = i + 1 ∧ s.reg 11 = .scalar i ∧ s.reg 12 = .scalar ((2 ^ (i+1) : ℕ) : ℝ)

def prepare (firstRound : Bool) : Text :=
  if firstRound then ops [.assignment (.constant 256 5),
    .assignment (.constant ((2 ^ (256 + 1) : ℕ) : ℝ) 12)]
  else ops [.assignment (.constant 1 3), .assignment (.arithmetic .add 11 3 5),
    .assignment (.arithmetic .add 12 12 12)]

def rank : Text := ops [.assignment (.copy 5 11), .assignment (.copy 6 13),
  .assignment (.arithmetic .add 3 1 14)]

def capacity : Text := .branch (.less 13 14) (assign (.arithmetic .add 14 3 15))
  (assign (.arithmetic .add 13 3 15))

def wipe : Text := ops [.assignment (.clear 0),
  .assignment (.clear 1),
  .assignment (.clear 2),
  .assignment (.clear 3),
  .assignment (.clear 4),
  .assignment (.clear 5),
  .assignment (.clear 6),
  .assignment (.clear 7),
  .assignment (.clear 8),
  .assignment (.clear 9),
  .assignment (.clear 10)]

def compute (firstRound : Bool) : Code :=
  .seq 0 ((prepare firstRound).code 0) (.seq 0 logarithm (.seq 0 quotient
    (.seq 0 (rank.code 0) (.seq 0 (capacity.code 0) (wipe.code 0)))))

variable {j : ℕ} {b : Bool}

theorem prepare_runs (s : Mem) (arg : Given b s j) :
    ∃ v, ((prepare b).code 0).Runs s v 6 s.size ∧ v.heap = s.heap ∧
      v.reg 5 = .scalar j ∧ v.reg 12 = .scalar ((2 ^ (j+1) : ℕ) : ℝ) := by
  cases b with
  | true =>
    have eq : j = 256 := arg
    subst j
    let v := (s.put 5 (.scalar 256)).put 12 (.scalar ((2 ^ (256+1) : ℕ) : ℝ))
    have ev : (prepare true).exec s = some v := rfl
    exact ⟨v, ((prepare true).sound 0 ev).1.mono (by decide) le_rfl, rfl,
      by change Word.scalar 256 = Word.scalar ((256 : ℕ) : ℝ); norm_num, rfl⟩
  | false =>
    obtain ⟨i, rfl, e, p⟩ := arg
    let v := ((s.put 3 (.scalar 1)).put 5 (.scalar ((i+1 : ℕ) : ℝ))).put 12
      (.scalar ((2 ^ (i+1+1) : ℕ) : ℝ))
    have ev : (prepare false).exec s = some v := by
      simp [prepare, ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, Store.put,
        e, p, v, pow_succ, mul_two]
    exact ⟨v, ((prepare false).sound 0 ev).1, rfl, rfl, rfl⟩

theorem capacity_runs (s : Mem) (one : s.reg 3 = .scalar 1)
    (d : s.reg 13 = .scalar (degree j)) (r : s.reg 14 = .scalar (rankBudget j)) :
    (capacity.code 0).Runs s (s.put 15 (.scalar (rankCapacity j))) 2 s.size := by
  apply (capacity.sound 0 _).1
  by_cases small : degree j < rankBudget j
  · simp [capacity, assign, Script.exec, Atom.exec, Assignment.eval, Comparison.target,
      Arithmetic.eval, one, d, r, small, rankCapacity, max_eq_right small.le]
  · simp [capacity, assign, Script.exec, Atom.exec, Assignment.eval, Comparison.target,
      Arithmetic.eval, one, d, r, small, rankCapacity, max_eq_left (le_of_not_gt small)]

def cleaned (s : Mem) := (((((((((((s.put 0 .nil).put 1 .nil).put 2 .nil).put 3 .nil).put 4 .nil).put 5 .nil).put 6 .nil).put 7 .nil).put 8 .nil).put 9 .nil).put 10 .nil)

theorem compute_runs (s : Mem) (arg : Given b s j) (big : 256 ≤ j) :
    ∃ t, (compute b).Runs s t (70 + 12 * (j+1)) s.size ∧ t.heap = s.heap ∧
      ∀ k, t.reg k = initialBank j k := by
  obtain ⟨v, prep, hv, exp, edge⟩ := prepare_runs s arg
  let w := second v j
  have reg1 : w.reg 1 = .scalar ((j+1)/degreeLog j : ℕ) := rfl
  have reg3 : w.reg 3 = .scalar 1 := rfl
  have reg5 : w.reg 5 = .scalar j := exp
  have reg6 : w.reg 6 = .scalar (degree j) := rfl
  let y := ((w.put 11 (.scalar j)).put 13 (.scalar (degree j))).put 14 (.scalar (rankBudget j))
  have ev : rank.exec w = some y := by
    simp [rank, ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, Store.put,
      reg1, reg3, reg5, reg6, y, rankBudget]
  let z := y.put 15 (.scalar (rankCapacity j))
  have cap := capacity_runs (j := j) y rfl rfl rfl
  have clear : wipe.exec z = some (cleaned z) := rfl
  have run := Routine.seq_runs 0 prep (Routine.seq_runs 0 (log_runs v exp big)
    (Routine.seq_runs 0 (quotient_runs v big) (Routine.seq_runs 0 (rank.sound 0 ev).1
      (Routine.seq_runs 0 cap (wipe.sound 0 clear).1))))
  have size : v.size = s.size := by rw [Store.size, hv]; rfl
  refine ⟨cleaned z, run.mono ?_ ?_, hv, ?_⟩
  · have bits : degreeLog j ≤ j := (Nat.sub_le ..).trans (Nat.log_le_self ..)
    have q := Nat.div_le_self (j+1) (degreeLog j)
    rw [show rank.cost = 6 by rfl, show wipe.cost = 22 by rfl]
    omega
  · change max s.size (max v.size (max v.size (max v.size (max v.size v.size)))) ≤ _
    simp [size]
  · intro k
    fin_cases k <;> first | rfl | exact edge

end DCH.Unified.Bootstrap.Functor.Counter
