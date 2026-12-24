module

public import DCH.Unified.Merger.GuardWindowBridge.Archive
public import DCH.Unified.Merger.GuardWindowBridge.Finish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Billing
open PointerBridgeSearch MergerCharges

def base (step init rate apply : ℕ) :=
  step*236+(init+28)*12+rate*434+apply*3+30000
def fixed := base ptrSearchStepClock ptrSearchInitClock Renew.localRate SymbolicApply.applyLinearConst
def extra := ptrSearchStepClock * 14
def rate := fixed+81 + 81*(unitPrice+extra)

private theorem ticks (step init rate apply l n d k x y g h s t r p z : ℕ)
    (units : n = 1+l+r) (moves : d ≤ 14*(l+16+z)) (count : k ≤ 2*l+12)
    (sizes : x+y ≤ 432*(1+l)) (gaps : g+h ≤ x+y)
    (spent : s+t ≤ 4*(l+26)) (patch : p ≤ l+2) :
    apply*(l+3)+12*l+1770+476*l+3796+(step*(d+k)+(init+28)*k+1)+3+
      (4*s+15+(x+1)*rate+3+(47*g+1))+3+(4*t+15+(y+1)*rate+3+(47*h+1))+
      (1+(7*p+4+(63*r+46))) ≤ base step init rate apply*n+step*14*z := by
  have a := Nat.mul_le_mul_left step (show d+k ≤ 236*n+14*z by omega)
  have b := Nat.mul_le_mul_left (init+28) (show k ≤ 12*n by omega)
  have c := Nat.mul_le_mul_right rate (show (x+1)+(y+1) ≤ 434*n by omega)
  have e := Nat.mul_le_mul_left apply (show l+3 ≤ 3*n by omega)
  rw [Nat.mul_add step (236*n),← Nat.mul_assoc,← Nat.mul_assoc] at a
  rw [← Nat.mul_assoc] at b e
  rw [Nat.add_mul,Nat.mul_comm (434*n),← Nat.mul_assoc] at c
  rw [base,Nat.add_mul _ 30000,Nat.add_mul _ (apply*3),Nat.add_mul _ (rate*434),
    Nat.add_mul (step*236)]
  omega

def price (l r p : ℕ) (rs : List SearchResult) (a b : Direction.Plan) :=
  Wire.cost l rs a b + Finish.cost p r

theorem clock {l r p z : ℕ} {a b : Direction.Plan} {qs : List Queue.Ticket}
    {rs : List SearchResult} (hit : List.Forall₂ Queue.Sound qs rs)
    (moves : (Queue.departures qs rs).length ≤ 14*(l+16+z))
    (count : qs.length ≤ 2*l+12)
    (sizes : a.w.size+b.w.size ≤ 432*(1+l))
    (spent : a.spent.keys.card+b.spent.keys.card ≤ 4*(l+26)) (patch : p ≤ l+2) :
    price l r p rs a b ≤ fixed*(1+l+r)+extra*z := by
  unfold price Wire.cost Dispatch.cost Front.cost Finish.cost
  rw [Queue.measured hit]
  exact ticks _ _ _ _ l _ _ _ _ _ a.w.gaps.length b.w.gaps.length _ _ _ _ _ rfl moves count
    sizes (by unfold Renew.Window.size;omega) spent patch

end Billing

end DCH.Unified.Merger.GuardWindowBridge
