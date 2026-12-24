module

public import DCH.IntervalTree.AddressSpans
public import DCH.IntervalTree.EpochWork
import Mathlib.Tactic

/-! The stable-address insertion stream has the same key set and
level-dependent split bill as the cached reference execution. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Addressed
open Cslib.Algorithms.Lean Kinetic

def run (g : ℕ) : List ℝ → TimeM ℕ State
  | [] => ⟨empty,0⟩
  | x::xs =>
    let pre := run g xs
    let z := add g x pre.ret
    ⟨z.ret.1,pre.time+z.time⟩

theorem run_ok {g} (hg : 2≤g) (xs : List ℝ) :
    (run g xs).ret.Valid g ∧ (run g xs).ret.root.forget = (Cached.Root.run g xs).ret := by
  induction xs with
  | nil => exact ⟨empty_valid _,rfl⟩
  | cons x xs ih =>
    refine ⟨(add_valid hg x _ ih.1).1,?_⟩
    change (add g x _).ret.1.root.forget = (Cached.Root.add g x _).ret
    rw [(add_sim ..).1,ih.2]

def splitHistory (g : ℕ) : List ℝ → List Event
  | [] => []
  | x::xs => (add g x (run g xs).ret).ret.2 ++ splitHistory g xs

theorem history_eq {g} (hg : 2≤g) (xs : List ℝ) : (splitHistory g xs).map Event.height =
    (Cached.Root.history g xs).map Cached.Split.height := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [splitHistory,Cached.Root.history,(add_sim g x (run g xs).ret).2.1,(run_ok hg xs).2,ih]

theorem split_work {g} (hg : 2≤g) (h : ℕ) (xs : List ℝ) :
    ((splitHistory g xs).map (fun e => splitPrice g h e.height)).sum ≤ (run g xs).ret.root.forget.keys.length*(14*h+2) := by
  rw [(run_ok hg xs).2]
  have eq := congrArg (fun ys => (ys.map (splitPrice g h)).sum) (history_eq hg xs)
  apply le_trans _ (Cached.Root.split_budget hg h xs)
  exact le_of_eq (by simpa [Function.comp_def] using eq)

theorem time_overhead {g} (hg : 2≤g) (xs : List ℝ) : (run g xs).time ≤ (Cached.Root.run g xs).time+
    xs.length*(8*(Nat.log g xs.length+1)+4) := by
  induction xs with
  | nil => simp [run,Cached.Root.run]
  | cons x xs ih =>
    let pre := (run g xs).ret
    let ref := (Cached.Root.run g xs).ret
    have price := (add_sim g x pre).2.2
    rw [(run_ok hg xs).2] at price
    have depth := (Cached.Root.bounds hg ref (Cached.Root.run_correct hg xs).1).1.trans
      (Nat.add_le_add_right (Nat.log_mono_right (Cached.Root.run_size hg xs)) 1)
    have grow : Nat.log g xs.length ≤ Nat.log g (xs.length+1) := Nat.log_mono_right (Nat.le_succ xs.length)
    change (run g xs).time+(add g x pre).time ≤ (Cached.Root.run g xs).time+(Cached.Root.add g x ref).time+_
    change (add g x pre).time ≤ (Cached.Root.add g x ref).time+8*ref.height+4 at price
    simp only [List.length_cons]
    rw [Nat.add_one_mul xs.length]
    have more := Nat.mul_le_mul_left xs.length (show 8*(Nat.log g xs.length+1)+4 ≤ 8*(Nat.log g (xs.length+1)+1)+4 by omega)
    omega

theorem endpoint_work {j} (hj : 256≤j) (xs : List ℝ) (n : xs.length ≤ 2^(j+6)) :
    (run (degree j) xs).time ≤ xs.length*(140*j) := by
  have ⟨_,_,levels,_⟩ := epoch_logs hj n
  have low := (epoch_logs hj n).1
  have deg := (epoch_parameters hj).1
  have base := epoch_endpoint_work hj xs n
  have plus := time_overhead deg xs
  have unit : 8*(Nat.log (degree j) xs.length+1)+4 ≤ 40*j := by
    nlinarith [Nat.mul_le_mul_left (Nat.log (degree j) xs.length+2) low]
  have p := Nat.mul_le_mul_left xs.length unit
  nlinarith

end DCH.IntervalTree.BTree.Addressed
