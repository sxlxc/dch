module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverSeed
import Mathlib.Tactic

/-! Bound the extra cost of dictionary probes and replay by a linear term in the exponent. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical
open Buckets (Config Fleet)
open Buckets.Renew.JournalAdapter (Work)
open Slot.Primary.Grove (Archived original)
open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
open ArenaChart
open PointerMachine.Reserve (Sealed high entryState)
local notation "slots_" => Buckets.Renew.JournalAdapter.InPlace.Expanded.W 105
variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {j N M n fee : ℕ}
  {a b : State hs baseHeap j} {past : Archived rep j} {R T : Finset Point}
  {frame : Rows 6} {big : 256≤j} {p : Point} {del : Bool}
set_option maxRecDepth 6000
open Buckets.Renew (width)
local notation "narrow" => Buckets.Renew.JournalAdapter.InPlace.Expanded.project
open SplitSession.Allocated.Marker (placed answered answered_reg answered_head query query_runs)
namespace Recover
variable {u v z : Machine} {S : Finset Point} {count time peak : ℕ}

namespace Framed
open SplitSession (cascadeCost cascade_cost_bound)
def ticketRate := 2*TicketTree.Flags.budget+TicketTree.issueRate+1543

private theorem tariff_le (rates : Clocks) (hs : Merger.Spec ops rep φ C) (j : ℕ) (d : Bool) :
    tariff rates hs j d ≤ cascadeCost hs rates.key rates.nav j (j^4) d + ticketRate*(j+1) := by
  cases d
  · change deposit rates hs j+probeTime j+8≤deposit rates hs j+_
    unfold probeTime ticketRate
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
    omega
  change windowBase hs rates.key rates.nav j+Slot.Primary.Grove.Cleanup.perPath (j^4)+2+
      2*probeTime j+200+inspectTime j≤
    cascadeBase hs rates.key rates.nav j+Slot.Primary.Grove.Cleanup.perPath (j^4)+ticketRate*(j+1)
  unfold probeTime ticketRate inspectTime
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
  unfold windowBase cascadeBase
  omega

def baseRate (hs : Merger.Spec ops rep φ C) :=
  priceMultiple measured.nav*Mutable.price hs (cascadeRate measured.key measured.nav) measured.nav

def editRate (hs : Merger.Spec ops rep φ C) :=
  shift+166+688*(baseRate hs+ticketRate)

private theorem edit_le {fee k q : ℕ} (pay : fee≤k*q) (pos : 0<q) :
    shift+(688*fee+166)≤(shift+166+688*k)*q := by
  have mul := Nat.mul_le_mul_left 688 pay
  have valid := Nat.le_mul_of_pos_right (shift+166) pos
  rw [Nat.add_mul,Nat.mul_assoc 688]
  omega

theorem charge_edit (hs : Merger.Spec ops rep φ C) (j : ℕ) (del : Bool) (p : Point) :
    charge hs j (.edit del p)≤editRate hs*quota j del := by
  have paid := (cascade_cost_bound hs measured.key measured.nav j (j^4) del).trans
    (Nat.mul_le_mul_left _ (cost_le hs (cascadeRate measured.key measured.nav) measured.nav le_rfl del))
  rw [←Nat.mul_assoc] at paid
  have valid : j+1≤quota j del := by unfold quota;split <;> omega
  apply edit_le (fee:=tariff measured hs j del) _ (by omega)
  rw [Nat.add_mul]
  exact (tariff_le measured hs j del).trans (Nat.add_le_add paid (Nat.mul_le_mul_left _ valid))

def queryRate :=
  shift+41+(SecondaryEpoch.verticalRate+79+(SecondaryEpoch.contactRate+68))*
    (40*(36*baseHeap.factor+13))

private theorem query_le (x y q j : ℕ) (base : q≤35) :
    shift+(q+x*pathTime j+2+4)≤
      (shift+41+(x+y)*(40*(36*baseHeap.factor+13)))*(j+1) := by
  have add := Nat.le_mul_of_pos_right (shift+41) (Nat.succ_pos j)
  have bill := Nat.mul_le_mul (Nat.le_add_right x y)
    (Nat.mul_le_mul_left (40*(36*baseHeap.factor+13)) (Nat.le_succ j))
  rw [Nat.mul_assoc 40] at bill
  rw [Nat.add_mul,Nat.mul_assoc (x+y)]
  refine le_trans ?_ (Nat.add_le_add add bill)
  unfold pathTime
  omega

theorem charge_vertical (hs : Merger.Spec ops rep φ C) (j : ℕ) (slope : ℝ) :
    charge hs j (.vertical slope)≤queryRate*(j+1) :=
  query_le _ _ 35 j le_rfl

theorem charge_contact (hs : Merger.Spec ops rep φ C) (j : ℕ) (p : Point) :
    charge hs j (.contact p)≤queryRate*(j+1) := by
  unfold queryRate
  rw [Nat.add_comm (SecondaryEpoch.verticalRate+79)]
  exact query_le _ _ 20 j (by decide)

end Framed
end Recover
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
