module

public import DCH.JoinDelete.ExtractorRouteCascadeState
public import DCH.JoinDelete.ExtractorRouteWire
import Mathlib.Tactic

/-! The occupancy allowance for the whole active route is linear in the three input hull lengths. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate.Routed.Site
open PointerMachine HeapFrame Merger
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig
open ExtractorMove (Mem)
open scoped Classical
variable {d : Physical.Directory} {a b c : Mem} {front back : Site}
    {S T U : Finset Point}

def futureRate (r : ℕ) := 3*(combined (bound r)+1)+5

private theorem invoice {a b n t r : ℕ}
    (first : a≤5*(1+n+t)) (second : b≤3*(1+n+t)) :
    a+r*b≤(3*r+5)*(1+n+t) := by
  have paid := Nat.mul_le_mul_left r second
  rw [Nat.add_mul _ 5 _,Nat.mul_comm 3,Nat.mul_assoc]
  exact (Nat.add_le_add first paid).trans_eq (Nat.add_comm ..)

private theorem allowance_moved (front back : Site) (H : Rows 9) :
    allowance (front.movedTo H) (back.movedTo H)=allowance front back := by
  unfold allowance
  congr 1

private theorem hidden_pay {a b x y N V : ℕ}
    (n : a=N) (m : b≤N+V) :
    4*(a-x)+(b-y)≤5*(1+N+V) ∧ 1+a+b+(a-x)≤3*(1+N+V) := by omega

private theorem small {N V : ℕ}
    (n : RimDelete.count front.input=N) (m : RimDelete.count back.input≤N+V) :
    spare front back≤5*(1+N+V) ∧ occupancy front back≤3*(1+N+V) :=
  hidden_pay (x:=front.input.visible.length) (y:=back.input.visible.length) n m

private theorem pay {a b n t : ℕ} (r : ℕ)
    (first : a≤5*(1+n+t)) (second : b≤3*(1+n+t)) :
    a+(combined (bound r)+1)*b≤futureRate r*(1+n+t) :=
  invoice (r:=combined (bound r)+1) first second

private theorem estimate {N V : ℕ}
    (n : RimDelete.count front.input=N) (m : RimDelete.count back.input≤N+V) :
    allowance front back≤futureRate Books.rate*(1+N+V) := by
  have both := small n m
  exact pay Books.rate both.1 both.2

theorem Initialized.allowance_bound {l r third N V : ℕ} {ans out}
    (start : Initialized d a l r third S T U N V b c front back ans out) (H : Rows 9) :
    allowance (front.movedTo H) (back.movedTo H)≤futureRate Books.rate*(1+N+V) := by
  obtain ⟨_,_,Y,_,low,_,high⟩ := start.run
  obtain ⟨_,_,_,_,first,_⟩ := low.actual
  obtain ⟨_,_,_,_,second,_⟩ := high.actual
  have n : RimDelete.count front.input=N := by rw [low.input];exact first.execution.amount
  have m : RimDelete.count back.input=Y.length+V := by rw [high.input];exact second.execution.amount
  rw [allowance_moved]
  exact estimate n (m.le.trans (Nat.add_le_add_right low.count _))

def capacityRate (r : ℕ) := startCap r+4+futureRate r

private theorem joinCap {m k z f w N V : ℕ} (r : ℕ)
    (size : z≤k) (high : k≤f)
    (space : f≤m+(startCap r+4)*(1+N+V))
    (permit : w≤futureRate r*(1+N+V)) :
    z+w≤m+capacityRate r*(1+N+V) := by
  rw [capacityRate,Nat.add_mul,←Nat.add_assoc m]
  exact Nat.add_le_add (size.trans (high.trans space)) permit

theorem Wired.capacity {l r third N V : ℕ} {slots : Point → List ℕ}
    {m n n' k : Mem} {x y : Site} {ans out}
    (joined : Wired d m l r third S T U N V slots n n' k x y ans out)
    {z : Mem} (size : z.size≤k.size) :
    z.size+allowance (x.movedTo z.heap) (y.movedTo z.heap)≤
      m.size+capacityRate Books.rate*(1+N+V) := by
  have footprint_ : k.size≤footprint m n k x y ans out :=
    le_trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)) (le_max_right _ _)
  exact joinCap Books.rate size footprint_ joined.peak (joined.init.allowance_bound z.heap)

end DCH.JoinDelete.Physical.ExtractorGate.Routed.Site
