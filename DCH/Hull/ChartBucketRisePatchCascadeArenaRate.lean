module

public import DCH.Hull.ChartBucketRisePatchCascadeArenaSeed
import Mathlib.Tactic

/-! One coefficient covers insertion, deletion and each read-only call. Only deletions consume the additional primary cleanup quota. -/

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

namespace SplitSession.Allocated
variable {u v : Desk} {foreign outside : Finset ℕ}
open Buckets.Renew (width)
variable {x y : Local}
open Sentinels.Symbolic.RecordKeys
variable {caller new_ region : Rows 10} {home dest base₀ : Home}
variable {cr : ℕ}

def editRate (hs : Merger.Spec ops rep φ C) (N M : ℕ) :=
  shift+166+688*(priceMultiple M*Mutable.price hs (cascadeRate N M) M)

private theorem edit_le {fee k q : ℕ} (pay : fee≤k*q) (pos : 0<q) :
    shift+(688*fee+166)≤(shift+166+688*k)*q := by
  have mul := Nat.mul_le_mul_left 688 pay
  have valid := Nat.le_mul_of_pos_right (shift+166) pos
  rw [Nat.add_mul,Nat.mul_assoc 688]
  omega

theorem charge_edit (hs : Merger.Spec ops rep φ C) (N M j : ℕ) (del : Bool) (p : Point) :
    charge hs N M j (j^4) (.edit del p)≤editRate hs N M*quota j del := by
  have paid := (cascade_cost_bound hs N M j (j^4) del).trans
    (Nat.mul_le_mul_left _ (cost_le hs (cascadeRate N M) M le_rfl del))
  rw [←Nat.mul_assoc] at paid
  exact edit_le paid (by unfold quota;split <;> omega)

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

theorem charge_vertical (hs : Merger.Spec ops rep φ C) (N M j : ℕ) (slope : ℝ) :
    charge hs N M j (j^4) (.vertical slope)≤queryRate*(j+1) :=
  query_le _ _ 35 j le_rfl

theorem charge_contact (hs : Merger.Spec ops rep φ C) (N M j : ℕ) (p : Point) :
    charge hs N M j (j^4) (.contact p)≤queryRate*(j+1) := by
  unfold queryRate
  rw [Nat.add_comm (SecondaryEpoch.verticalRate+79)]
  exact query_le _ _ 20 j (by decide)

end SplitSession.Allocated
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller.Terminal.Mutable
