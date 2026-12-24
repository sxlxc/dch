module

public import DCH.Hull.ChartBucketRisePatchCascadeCreditLoop
public import DCH.Hull.ChartBucketRisePatchTicketSplitInsert
public import DCH.Hull.ChartBucketRisePatchTicketSplitRetire
import Mathlib.Tactic

/-! Charge the actual cascade to the journal's existing deposits. The physical bank is counted once. -/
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



def weighted (N M : ℕ) (a : State hs baseHeap j) (fund : ℕ) :=
  fund + priceMultiple M * credit (cascadeRate N M) M a 0

private theorem combine_charges {front work pre post fee clock before after budget N M : ℕ}
    (run : work+post≤pre+priceMultiple M*fee+(cascadeRate N M+21)*clock+8)
    (pay : front+(fee+(rate (cascadeRate N M) M+21)*clock+8)+after≤before+budget) :
    front+work+(post+priceMultiple M*after)≤pre+priceMultiple M*before+priceMultiple M*budget := by
  have increase : cascadeRate N M ≤ rate (cascadeRate N M) M :=
    split_rate_bound (accountIndex N) M
  have more := Nat.mul_le_mul_right clock (Nat.add_le_add_right increase 21)
  have units : front+(rate (cascadeRate N M) M+21)*clock+8 ≤
      priceMultiple M*(front+(rate (cascadeRate N M) M+21)*clock+8) :=
    Nat.le_mul_of_pos_left _ (by unfold priceMultiple;omega)
  have paid := Nat.mul_le_mul_left (priceMultiple M) pay
  simp only [Nat.mul_add] at paid units
  omega

theorem cascade_insertion (N M : ℕ) (a : State hs baseHeap j) (p : Point) (big room fresh)
    (before after w : ℕ) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    let clock := (batch b a.data.idx plan.journal.ret).time
    w+after≤before+priceMultiple M*supplement M b a.data.idx plan.journal.ret+(cascadeRate N M+21)*clock+8 →
    (Epoch.Registry.rate+2169)*(j+1)+80075*plan.primary+1591+1+w+weighted N M b after≤
      weighted N M a before+priceMultiple M*(insertRate hs (cascadeRate N M) M*(j+1)) := by
  intro b plan clock run
  refine combine_charges run ?_
  apply insertion_charge _ _ _ _ big room fresh 0 0 _
  simp only [Nat.zero_add,Nat.add_zero,clock,plan,b]
  omega

theorem cascade_retirement (N M : ℕ) (a : State hs baseHeap j) (p : Point) (big live)
    (before after w : ℕ) :
    let b := (a.erase p big live).ret
    let plan := emitErase a p big live
    let clock := (batch b a.data.idx plan.journal.ret).time
    w+after≤before+priceMultiple M*supplement M b a.data.idx plan.journal.ret+(cascadeRate N M+21)*clock+8 →
    w+weighted N M b after≤weighted N M a before+priceMultiple M*retireBudget hs (cascadeRate N M) M j := by
  intro b plan clock run
  rw [←Nat.zero_add w]
  refine combine_charges run ?_
  rw [Nat.zero_add]
  apply retire_charge _ _ _ _ big live 0 0 _
  simp only [Nat.zero_add,Nat.add_zero]
  exact le_rfl

end Mutable
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
