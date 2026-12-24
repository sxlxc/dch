module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverErase
import Mathlib.Tactic

/-! Read-only desk and recovery dictionary share the protected program state. -/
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

open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
set_option maxRecDepth 6000

def enter (u : Machine) (p : Point) := (u.put 1 (.scalar p.1)).put 2 (.scalar p.2)
theorem argument (u : Machine) (p : Point) : Given (enter u p) p := by
  simp [enter,Given,Store.put]

theorem Ready.entered (old : Ready u frame past a fee R n) (p : Point) :
    Ready (enter u p) frame past a fee R n :=
  ⟨old.1,old.2.same (((Safe.refl u).put 1 (by decide) _).put 2 (by decide) _) rfl⟩

def up (u : Machine) := Store.extra (R:=depth+26) (K:=24) u

theorem banked (u : Machine) (y : SplitSession.Desk) :
    TicketTree.Flags.Keeps (dict u) (dict (y.extend (up u))) := by
  have keep (i : Fin 24) : (dict (y.extend (up u))).reg i=(dict u).reg i := by
    change (y.extend (up u)).reg (Fin.natAdd (9+((width+W 105)+26)) i)=_
    simp only [Store.extend,Fin.addCases_right];rfl
  exact ⟨keep 0,keep 16,keep 17⟩

theorem bank_back (u : Machine) (y : SplitSession.Desk) : bank (y.extend (up u))=y :=
  Store.base_extend y (up u)

theorem bank_run {op : Routine (depth+26) 6} {y : SplitSession.Desk} {time peak : ℕ}
    (run : op.Runs (bank u) y time peak) : (op.bank 24).Runs u (y.extend (up u)) time peak := by
  have go := op.bank_runs (up u) run
  rw [show (bank u).extend (up u)=u from Store.extend_base (K:=24) u] at go
  exact go

theorem Indexed.query {y : SplitSession.Desk} (old : Indexed u frame past a fee status n)
    (heap : y.heap=(bank u).heap) (regs : (SplitSession.work y).extra=(work u).extra) :
    Indexed (y.extend (up u)) frame past a fee status n := by
  obtain ⟨h,sep,chart,ok⟩ := old
  change TicketTree.Flags.State h (dict u) status n at ok
  refine ⟨h,sep,?_,ok.transfer (banked u y)⟩
  unfold work;rw [bank_back]
  exact chart.change (t:=SplitSession.core y) heap (projected_extra regs)

end Recover

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
