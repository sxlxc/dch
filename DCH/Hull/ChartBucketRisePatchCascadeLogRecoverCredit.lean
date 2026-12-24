module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverDirect
import Mathlib.Tactic

/-! Prepay only the later dictionary probe and actual insertion of a revived point. The chart credit itself includes all cascade splits. -/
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


open Slot.Primary
open Grove (Archived ArchivedForest)
open Grove.Cleanup (time space Bill)
variable {past : Archived rep j} {big : 256≤j} {live : p∈a.data.live}


local notation "WideStore" => JournalAdapter.InPlace.Expanded.Wide
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
local notation "mapped" => JournalAdapter.InPlace.Expanded.regs 105
variable {wide : WideStore 105} {tag : Word}
open Grove.Cleanup (Log perPath)

open Merger.Physical.BridgeCode (Atom)

open Merger.Physical.BridgeCode (Script assign load)
open Parametric.Outer Kinetic.Tournament
open TicketTree.Flags (Status flags)
open Grove (original Postponed tombstones)
open JournalAdapter.InPlace.Expanded (W)
namespace Recover
variable {R T : Finset Point} {ps : List Point}
set_option maxRecDepth 6000
variable {u v z : Machine} {status : Point → Status} {w : Word}


open DeferredEdits (Small)

def Ready (u : Machine) (frame : Rows 6) (past : Archived rep j) (a : State hs baseHeap j)
    (fee : ℕ) (R : Finset Point) (n : ℕ) :=
  R⊆pendingPoints a past ∧ Indexed u frame past a fee (flags (pendingPoints a past) R) n

def credit (rates : Clocks) (a : State hs baseHeap j) (fee : ℕ) (past : Archived rep j)
    (R : Finset Point) :=
  rates.funds a fee past+(probeTime j+100)*(pendingPoints a past).card+
    deposit rates hs j*R.card

def insertPrice (rates : Clocks) (hs : Merger.Spec ops rep φ C) (j : ℕ) :=
  deposit rates hs j+probeTime j+8

theorem insertPrice_linear (rates : Clocks) (hs : Merger.Spec ops rep φ C) :
    ∃C,∀j,insertPrice rates hs j≤C*(j+1) := by
  refine ⟨rates.insertBudget hs+TicketTree.Flags.budget+12,?_⟩
  intro j
  unfold insertPrice deposit probeTime
  rw [Nat.add_mul,Nat.add_mul]
  omega

def unitPrice (rates : Clocks) (hs : Merger.Spec ops rep φ C) (j : ℕ) :=
  windowBase hs rates.key rates.nav j + perPath (j^4) + 2

def price (rates : Clocks) (hs : Merger.Spec ops rep φ C) (j : ℕ) :=
  unitPrice rates hs j+2*probeTime j+200


def Within (j n : ℕ) := n≤2^(j+1)

theorem Within.weaken {m : ℕ} (ok : Within j n) (le : m≤n) : Within j m := le.trans ok

theorem Ready.initial (hs : Merger.Spec ops rep φ C) (start : Cold (narrow (work u)) j)
    (root_ : u.reg (mount 0)=.nil) (count : u.reg (mount 16)=.nil)
    (power : u.reg (mount 17)=.nil) :
    Ready u u.heap (original (startState hs j)) (startState hs j) 0 ∅ 0 := by
  refine ⟨Finset.empty_subset _,∅,Finmap.disjoint_empty _, .initial start (by rw [Finmap.empty_union];rfl),?_⟩
  have empty : pendingPoints (startState hs j) (original (startState hs j))=∅ :=
    Finset.card_eq_zero.mp ((pending_count (.start _)).trans (outstanding_original _))
  rw [empty]
  exact TicketTree.Flags.initial root_ count power

end Recover

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
