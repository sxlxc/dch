module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverQueries
public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverEdit
import Mathlib.Tactic

/-! Record edits and query responses in program order. -/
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
open Restoration (revive_one clear_one suspend_one)
variable {u v z : Machine} {status : Point → Status} {w : Word}

open LowHistory (Request issued)
open Mixed.Forest.Session (Action updates)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
variable {S : Finset Point} {actions : List Action} {time peak count : ℕ}
/-- Every answer is read out before the next operation changes the public
ports. The work parameter bills edits only. The other two constructors
give the worst-case cost of each query, with no access to edit credit. -/
inductive Calls (j : ℕ) (peak : ℕ) :
    Finset Point → Machine → Machine → ℕ → List Action → Prop where
  | done {S : Finset Point} {u : Machine} (small : u.size≤peak) : Calls j peak S u u 0 []
  | update {S : Finset Point} {u v y : Machine} {d : Bool} {p : Point} {m n : ℕ} {xs : List Action}
      (run : (edit d).Runs (enter u p) v m peak)
      (tail : Calls j peak ((editOp d p).apply S) v y n xs) :
      Calls j peak S u y (m+n) (.update d p::xs)
  | vertical {S : Finset Point} {u v y : Machine} {ans : Option Point} {n : ℕ} {xs : List Action} (q : Ratio)
      (run : (SplitSession.maxRead.bank 24).Runs (enter u (q.num,q.den)) v (readTime j) peak)
      (heap : v.heap=u.heap) (reply : PointReply (bank v) ans)
      (correct : DirectionalAnswer S q.value ans)
      (tail : Calls j peak S v y n xs) :
      Calls j peak S u y n (.vertical q::xs)
  | contact {S : Finset Point} {u v y : Machine} {ans : Option Point} {n : ℕ} {xs : List Action} (p : Point)
      (run : (SplitSession.touchRead.bank 24).Runs (enter u p) v (touchTime j) peak)
      (heap : v.heap=u.heap) (reply : PointReply (bank v) ans)
      (correct : ContactResult S p ans)
      (tail : Calls j peak S v y n xs) :
      Calls j peak S u y n (.contact p::xs)

theorem Calls.enlarge (seq : Calls j peak S u v time actions) (more : peak≤cap) :
    Calls j cap S u v time actions := by
  induction seq with
  | done small => exact .done (small.trans more)
  | update run _ ih => exact .update (run.mono le_rfl more) ih
  | vertical q run heap reply correct _ ih =>
    exact .vertical q (run.mono le_rfl more) heap reply correct ih
  | contact p run heap reply correct _ ih =>
    exact .contact p (run.mono le_rfl more) heap reply correct ih

end Recover

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
