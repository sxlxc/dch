module

public import DCH.Hull.ChartBucketSeekResident
import Mathlib.Tactic

/-! Charge every level and every binary comparison of the physical
path to the corresponding symbolic insertion on that very hierarchy. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf powers)
open HierarchySeekMachine (steps walkTime walkTime_le)
open PageSeekMachine (visits goLeft)
open scoped Classical

theorem visits_time {α : Type} (x : Key) (p : Page α) (fs : List (Page.Frame α)) :
    PageSeekMachine.visits x p≤(p.seek x fs).time := by
  induction p generalizing fs with
  | tip => simp [PageSeekMachine.visits]
  | fork lo hi a b l r il ir =>
    have left := il (.left r::fs)
    have right := ir (.right l::fs)
    by_cases eq : (test (.key x) (.separator a b)).ret=.lt <;>
      simp [PageSeekMachine.visits,goLeft,Page.seek,eq] <;> omega

theorem steps_time (x : Key) (g parent fresh k : ℕ) (t : Sentinels.Symbolic.RecordKeys.Tree k) :
    steps x k t≤(growWrites g x parent fresh k t).time := by
  induction k generalizing parent with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have below := ih t.1 (t.2.dir.seek x []).ret.1.entry.data
    have here := visits_time x t.2.dir []
    simp only [steps,growWrites]
    omega

variable {c : Config} {epoch : Epoch} {k : ℕ} {t : Sentinels.Symbolic.Tree k}

def keyTime (c : Config) (epoch : Epoch) (x : Leaf) :=
  (Sentinels.Symbolic.insertKey baseHeap.toVerticalHeap c.point (powers c.tag)
    (degree c.exponent) epoch x).time

theorem count_le (x : Leaf) (root : epoch.tree.root=.live k t) :
    count c x k t≤keyTime c epoch x := by
  let j := degree c.exponent
  let n := epoch.tree.fresh
  have price := steps_time (Key.named c.tag x) j n (n+1) k (tree c k t)
  unfold tree at price
  rw [grow_named] at price
  apply Nat.le_trans price
  unfold keyTime
  simp only [Sentinels.Symbolic.insertKey,Sentinels.Symbolic.put,root,j,n]
  split <;> omega

def factor (N : ℕ) := 18*(N+84)+4
def base : ℕ := 11+18*(HierarchySeekMachine.begin_.cost+2)+3

theorem expense_le (N : ℕ) (x : Leaf) (root : epoch.tree.root=.live k t) :
    expense N c x k t+4*count c x k t+3≤factor N*keyTime c epoch x+base := by
  have bound := Nat.mul_le_mul_left (factor N) (count_le (c:=c) x root)
  have walk := walkTime_le N (Key.named c.tag x) k (tree c k t)
  change _≤(N+84)*count c x k t+1 at walk
  unfold factor at bound
  rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mul (18*(N+84)), Nat.mul_assoc 18 (N+84)] at bound
  unfold expense cost factor base
  rw [Nat.add_mul (18*(N+84)),Nat.mul_assoc 18 (N+84)]
  omega

end DCH.Primal.Physical.ChartIndex.Buckets.Seek
