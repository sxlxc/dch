module

public import DCH.Hull.ChartBucketRisePatchTicketCoverage
import Mathlib.Tactic

/-! Expose the fixed-epoch charge for the marked editor, including deferred cleanup. For block masses up to j⁴ this has exactly the deletion term of the base vertical heap. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


open Buckets (Config Fleet Archive)
open Buckets.Renew
open Buckets.Renew.JournalAdapter (operand localStore Work Preserved duration multiplier)
open Buckets.Batch (atExtra)
open Slot.Primary.Lift
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
namespace Terminal

variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

variable {A : ArchiveRows} {k : Rows 6} {g : Fleet} {p : Point}
  {fb : Sentinels.Symbolic.RecordKeys.Row} {side : Word}


variable {d : Config} {base next q : Rows 6}

open Buckets (Routing)
open BucketMemory.Native.Historical (SideAt)

open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
variable {src dst : Buckets.Renew.Mem} {out : Buckets.Epoch}
  {e : Buckets.Batch.Extras} {M n fee : ℕ}
  {post : Config} {rep₀ : Sentinels.Symbolic.Report}

open Buckets.Renew.JournalAdapter (launch routed invoke invoke_runs)
open Buckets.Seek.Up.Flat.Feed (bootstrap work growth reserved)
local notation "navTime" => NavigationCompare.clock
local notation "keyTime" => PageKeyMachine.clock
variable {i : ℕ} {r : Driver.Row}

open Buckets.Seek.Up (Parent Layout)
variable {z : Parent} {tab : Layout} {cap : ℕ}

variable {B : ArchiveRows} {own rest : Rows 6}
open Buckets.First (retain recover extract)


namespace Mutable
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor (Endpoint)
open Buckets.Renew.JournalAdapter.InPlace (degreeLane)
open Buckets.Renew.JournalAdapter.InPlace.Unified (Available Accepts command_runs)
variable {keep : BlockImage j → Prop} {N : ℕ}
local notation "IP" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.Published
local notation "amount" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.amount
local notation "capacity" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.capacity

variable {b : State hs baseHeap j} {src_ after oldFrame : Rows 6}
  {more : BlockImage j → Prop}


open Slot.Primary.Grove (Archived original)
open Slot.Primary.Grove.Historical (Fresh)
variable {past target : Archived rep j}


open Slot.Primary.Grove.Cleanup (perPath)
open LowHistory (Request issued)
open Mixed.Forest (Execution)
open DeferredEdits (suspended)
variable {big : 256≤j} {R T : Finset Point} {xs : List Request} {del : Bool}


def price (hs : Merger.Spec ops rep φ C) (N M : ℕ) :=
  insertRate hs N M+18+
    (scale N M*Tagged.factor hs baseHeap.toVerticalHeap+extraRate M+
      (Epoch.Registry.rate+48)+58744+1362)

def quota (j : ℕ) (del : Bool) :=
  if del then (j+1)+(baseCost (j^4))^2 else j+1

private theorem path_le (mass : n≤j^4) :
    perPath n ≤ 58744*(baseCost (j^4))^2+344 := by
  have lg : Nat.log 2 n+1≤logBudget (j^4) := by
    have less := Nat.log_mono_right (b:=2) (show n≤n+1 from Nat.le_succ _)
    have bound := Nat.log_le_clog 2 (n+1)
    have first : Nat.log 2 n+1≤logBudget n := by unfold logBudget; omega
    exact first.trans (Rebuild.logBudget_mono mass)
  have cap_ : n*(Nat.log 2 n+1)≤baseCost (j^4) := Nat.mul_le_mul mass lg
  have sq : ∀x:ℕ,x≤x^2 := by intro x; exact Nat.le_self_pow (by decide) x
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (cap_.trans (sq _))) _

private theorem charge_bound {x y z j b p : ℕ} (path : p≤58744*b+344) :
    x*((j+1)+b)+y*b+8+z*(j+1)+456*j+554+p≤
      (x+y+z+58744+1362)*((j+1)+b) := by
  have yz := Nat.mul_le_mul_left y (Nat.le_add_left b (j+1))
  have zz := Nat.mul_le_mul_left z (Nat.le_add_right (j+1) b)
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

theorem cost_le (hs : Merger.Spec ops rep φ C) (N M : ℕ)
    (mass : n≤j^4) (del : Bool) :
    cost hs N M j n del≤price hs N M*quota j del := by
  cases del with
  | false => exact Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  | true =>
    simp only [cost,quota,ite_true,cleanBase,retireBudget,price]
    rw [←Nat.mul_assoc]
    exact (charge_bound (path_le mass)).trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))

def bill (j : ℕ) (xs : List Request) :=
  (xs.map (fun r => quota j r.1)).sum

theorem total_le (hs : Merger.Spec ops rep φ C) (N M : ℕ)
    (mass : n≤j^4) (xs : List Request) :
    total hs N M j n xs≤price hs N M*bill j xs := by
  induction xs with
  | nil => simp [total,bill]
  | cons x xs ih =>
    unfold total bill
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (cost_le hs N M mass x.1) ih

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
