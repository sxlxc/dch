module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverRead
import Mathlib.Tactic

/-! Query results for the live points also apply to revived interior points. -/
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
variable {actions : List Action} {time peak count : ℕ}

set_option maxHeartbeats 1200000
theorem Ready.vertical (big : 256≤j) (old : Ready u frame past a fee R n) (q : Ratio) :
    ∃v ans,(SplitSession.maxRead.bank 24).Runs (enter u (q.num,q.den)) v (readTime j) (u.size+pathTime j) ∧
      v.heap=u.heap ∧ PointReply (bank v) ans ∧ DirectionalAnswer (a.data.live ∪ R) q.value ans ∧
      Ready v frame past a fee R n := by
  let y := enter u (q.num,q.den)
  have present := old.entered (q.num,q.den)
  obtain ⟨h,dis,chart,valid⟩ := present.2
  have arg := argument u (q.num,q.den)
  obtain ⟨z,ans,go,heap,regs,reply,ok⟩ :=
    SplitSession.read_max (u:=bank y) (SplitSession.usable (u:=bank y) chart.read) big q ⟨arg.1,arg.2⟩
  refine ⟨_,ans,bank_run (u:=y) go,heap,?_,Revived.directional chart.history old.1 ok,old.1,present.2.query heap regs⟩
  rw [bank_back];exact reply

theorem Ready.contact (big : 256≤j) (old : Ready u frame past a fee R n) (p : Point) :
    ∃v ans,(SplitSession.touchRead.bank 24).Runs (enter u p) v (touchTime j) u.size ∧
      v.heap=u.heap ∧ PointReply (bank v) ans ∧ ContactResult (a.data.live ∪ R) p ans ∧
      Ready v frame past a fee R n := by
  let y := enter u p
  have present := old.entered p
  obtain ⟨h,dis,chart,valid⟩ := present.2
  have arg := argument u p
  obtain ⟨z,ans,go,heap,regs,reply,ok⟩ :=
    SplitSession.read_contact (u:=bank y) (SplitSession.usable (u:=bank y) chart.read) big p ⟨arg.1,arg.2⟩
  refine ⟨_,ans,bank_run (u:=y) go,heap,?_,Revived.contact chart.history old.1 ok,old.1,present.2.query heap regs⟩
  rw [bank_back];exact reply

end Recover

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
