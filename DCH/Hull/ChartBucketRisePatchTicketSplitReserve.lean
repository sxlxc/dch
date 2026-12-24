module

public import DCH.Hull.ChartBucketRisePatchTicketSplitSession
import Mathlib.Tactic

/-! The additional structural potential costs at most one quartic allowance for the entire epoch. -/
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
open Buckets.Seek.Up.Flat.Rise.Adapter.Probe (accepts)
local notation "PP" => Buckets.Seek.Up.Flat.Rise.Adapter.Probe.Published
local notation "ProbeClock" => Buckets.Seek.Up.Flat.Rise.clock
local notation "ProbePast" => Buckets.Seek.Up.Flat.Rise.past
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
variable {wide next_ : WideStore 105}

open JournalAdapter.InPlace.Expanded (callerLane loaded public_port port_unchanged degree_unchanged caller)
local notation "newRate" => JournalAdapter.InPlace.Expanded.multiplier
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


open Mixed (Capped)
open IntervalTree.BTree Maintenance

theorem block_cap : Capped blockCap 2 := by
  refine ⟨1,fun j big => ?_⟩
  rw [one_mul]
  have cap := (epoch_blocks (n:=0) big (Nat.zero_le _)).2.2
  rw [Nat.mul_succ] at cap
  omega

theorem chunk_cap : Capped chunkSize 1 := by
  refine ⟨1,fun j big => ?_⟩
  rw [pow_one,one_mul]
  exact (epoch_parameters big).2.2.2.1

theorem move_cap : Capped (fun j => BucketMemory.Native.charge (j^4)) 1 := by
  simp only [BucketMemory.Native.charge,BucketMemory.Native.relocateCost,SecondaryHeader.epochPrice,
    Incremental.ResidentBase.editCost,Bool.false_eq_true,ite_false,Nat.add_zero]
  exact (((Capped.const _).mul Capped.quartic_log).add (Capped.const 208)).add (Capped.const 196)

theorem reserve_cap (M : ℕ) : Capped (splitPrice₁ M) 4 := by
  have path := ((Capped.const 2).mul Capped.degree_le).mul chunk_cap
  have homes := block_cap.mul ((Capped.const 2).mul ((Capped.const 2).mul chunk_cap))
  have count := (((Capped.const 65536).mul path).add (Capped.const 1)).add homes
  have unit := (Capped.const (Buckets.Split.unit M+148)).add ((Capped.const 2).mul move_cap)
  exact count.mul unit

theorem reserve_bound (M : ℕ) :
    ∃s,∀{j},256≤j → ∀idx,reserveSplit M j idx≤s*j^4 := by
  obtain ⟨s,h⟩ := reserve_cap M
  exact ⟨s,fun {j} big idx => by unfold reserveSplit;split;exact h j big;exact Nat.zero_le _⟩

theorem split_work_bound (hs : Merger.Spec ops rep φ C) (big : 256≤j)
    (a : State hs baseHeap j) (N M : ℕ) {budget w : ℕ}
    (paid : w+splitCredit N M n a fee past≤
      credit (splitRate N M) M (startState hs j) 0+budget) :
    w≤startRate hs (splitRate N M) M*(4*j^4)+budget := by
  exact work_bound hs big _ _ _ paid

end SplitSession

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
