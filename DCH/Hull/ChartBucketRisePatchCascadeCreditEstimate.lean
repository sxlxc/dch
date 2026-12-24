module

public import DCH.Hull.ChartBucketRisePatchCascadeCreditSession
public import DCH.Hull.ChartBucketRisePatchTicketSplitReserve
import Mathlib.Tactic

/-! The history charge increases the request bound by a constant. The initial symbolic balance is still paid once per epoch. -/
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


local notation "WideStore" => JournalAdapter.InPlace.Expanded.Wide
open Perturb Filter
local notation "PP" => Buckets.Seek.Up.Flat.Rise.Adapter.Probe.Published
local notation "ProbeClock" => Buckets.Seek.Up.Flat.Rise.clock
local notation "ProbePast" => Buckets.Seek.Up.Flat.Rise.past
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
variable {wide next_ : WideStore 105}

open JournalAdapter.InPlace.Expanded (callerLane loaded public_port port_unchanged degree_unchanged caller)
local notation "newRate" => JournalAdapter.InPlace.Expanded.multiplier

open Rise.Adapter.FullEdit (accountIndex)

variable {b : State hs baseHeap j} {src_ after oldFrame : Rows 6}
  {more : BlockImage j → Prop}

open Slot.Primary
open Grove (Archived ArchivedForest original)
open Grove.Historical (Fresh)
open Grove.Cleanup (perPath time space Bill)
variable {past target : Archived rep j} {big : 256≤j} {live : p∈a.data.live}
local notation "mapped" => JournalAdapter.InPlace.Expanded.regs 105
local notation "lift_runs" => JournalAdapter.InPlace.Expanded.bank_runs


open LowHistory (Request issued)
open DeferredEdits (suspended)
variable {R T : Finset Point} {xs : List Request} {del : Bool}
open Mixed.Forest.Session (Action)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
local notation "edits" => Mixed.Forest.Session.updates
variable {ops₀ : List Action}
local notation "slots_" => JournalAdapter.InPlace.Expanded.W 105

open Parametric.Outer Kinetic.Tournament
open VerticalFold (SmallReply smallPort)
namespace SplitSession

variable {u v : Desk} {S : Finset Point} {w peak : ℕ}



private theorem bigger {r x y z p : ℕ} (large : 1≤p) :
    p*r+x+y+z ≤ p*(r+x+y+z) := by
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.le_mul_of_pos_left _ large))
    (Nat.le_mul_of_pos_left _ large)) (Nat.le_mul_of_pos_left _ large)

theorem cascade_cost_bound (hs : Merger.Spec ops rep φ C) (N M j n : ℕ) (del : Bool) :
    cascadeCost hs N M j n del≤priceMultiple M*cost hs (cascadeRate N M) M j n del := by
  have large : 1≤priceMultiple M := by unfold priceMultiple;omega
  cases del with
  | false =>
    simp only [cascadeCost,cost,Bool.false_eq_true,ite_false]
    rw [←Nat.mul_assoc (priceMultiple M),Nat.mul_add (priceMultiple M)]
    exact Nat.mul_le_mul_right _ (Nat.add_le_add le_rfl (Nat.le_mul_of_pos_left _ large))
  | true =>
    simp only [cascadeCost,cost,ite_true,cascadeBase,cleanBase]
    rw [Nat.mul_add (priceMultiple M) _ (perPath n)]
    exact Nat.add_le_add (bigger large) (Nat.le_mul_of_pos_left _ large)

theorem cascade_total_bound (hs : Merger.Spec ops rep φ C) (N M j n : ℕ) (xs : List Request) :
    cascadeTotal hs N M j n xs≤priceMultiple M*total hs (cascadeRate N M) M j n xs := by
  induction xs with
  | nil => simp [cascadeTotal,total]
  | cons r rs ih =>
    unfold cascadeTotal total
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (cascade_cost_bound ..) ih

private theorem work_paid {scale x y fee w extra keep u v budget p : ℕ}
    (paid : w+(fee+p*(0+scale*v+extra)+keep)≤p*(0+scale*u)+budget)
    (balance : u≤v+x*y) :
    w≤p*(scale*x)*y+budget := by
  have h := Nat.mul_le_mul_left p (Nat.mul_le_mul_left scale balance)
  rw [Nat.mul_add scale,←Nat.mul_assoc scale x,Nat.mul_add,←Nat.mul_assoc p _ y] at h
  rw [Nat.zero_add,Nat.zero_add,Nat.mul_add] at paid
  omega

set_option maxRecDepth 4096 in
theorem cascade_work_bound (hs : Merger.Spec ops rep φ C) (big : 256≤j)
    (a : State hs baseHeap j) (N M : ℕ) {budget w : ℕ}
    (paid : w+cascadeCredit N M n a fee past≤
      priceMultiple M*credit (cascadeRate N M) M (startState hs j) 0+budget) :
    w≤priceMultiple M*startRate hs (cascadeRate N M) M*(4*j^4)+budget := by
  rw [cascadeCredit,weighted,credit,credit,extraCredit.zero (startState hs j) M big rfl rfl,
    Nat.add_zero] at paid
  exact work_paid paid (((startState hs j).data.empty_bank rfl).trans (a.data.preserved big base_mono))

end SplitSession

end Mutable
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
