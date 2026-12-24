module

public import DCH.Hull.ChartBucketRisePatchCascadeLogRecoverSignal
import Mathlib.Tactic

/-! Test whether to erase a revived entry and route the cleanup log. -/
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

open Slot.Primary.Grove.Cleanup (Log)
open Merger.Physical.BridgeCode renaming ops → instructions
variable {xs : List Point} {row : Fin 6 → Word}
set_option maxRecDepth 6000

def indicator := (Assignment.constant 1 (scratch 1)).routine 6
def flagged (u : Machine) : Machine := u.put (scratch 1) (.scalar 1)
def gate : Code := .seq 0 indicator probe
def restored : Comparison total := .equal (mount 20) (scratch 1)
def hidden : Comparison total := .equal (scratch 0) (scratch 1)
def finishLog : Code := .branch hidden (mark .stale) replay
def realErase (op : Routine (depth+1) 6) : Code := .seq 0 (op.bank 49) finishLog
def removeWith (op : Routine (depth+1) 6) : Code :=
  .seq 0 gate (.branch restored (mark .stale) (realErase op))

theorem gate_runs (old : Indexed u frame past a fee status n)
    (arg : Given u p) (lim : n≤2^(j+1)) :
    ∃v i,gate.Runs u v (2+probeTime j) (u.size+2) ∧ Given v p ∧
      Indexed v frame past a fee status (n+1) (some p) ∧
      v.reg (scratch 1)=.scalar 1 ∧ v.reg (mount 20)=TicketTree.Flags.encode i (status p) := by
  have start : indicator.Runs u (flagged u) 1 u.size := Assignment.runs rfl
  have save : Safe u (flagged u) :=
    (Safe.refl u).put (scratch 1) (by simp [scratch]) _
  have held : Given (flagged u) p := by simpa [Given,flagged,Store.put] using arg
  obtain ⟨v,i,go,kept,ready,_,word⟩ := (old.same save rfl).lookup held lim
  refine ⟨v,i,(Routine.seq_runs 0 start go).mono le_rfl
    (max_le (Nat.le_add_right ..) le_rfl),kept.given held,ready,?_,word⟩
  exact (kept (Fin.natAdd depth 1)).trans (show (flagged u).reg (scratch 1)=.scalar 1
    from Function.update_self ..)

theorem gate_path (op : Routine (depth+1) 6) {cost peak : ℕ} {hit : Bool}
    (scan : gate.Runs u v (2+probeTime j) (u.size+2))
    (test : restored.target v=some hit)
    (go : (if hit then mark .stale else realErase op).Runs v z cost peak) :
    (removeWith op).Runs u z (2+probeTime j+1+(cost+1)) (u.size+(2+probeTime j+1+(cost+1))) :=
  (Routine.seq_runs 0 scan
    (Routine.branch_runs (P:=mark .stale) (Q:=realErase op) test go)).peak_by_time

theorem log_path {op : Routine (depth+1) 6} {time cost peak : ℕ} {hit : Bool}
    (go : (op.bank 49).Runs u v time (u.size+time))
    (test : hidden.target v=some hit)
    (run : (if hit then mark .stale else replay).Runs v z cost peak) :
    (realErase op).Runs u z (time+1+(cost+1)) (u.size+(time+1+(cost+1))) :=
  (Routine.seq_runs 0 go
    (Routine.branch_runs (P:=mark .stale) (Q:=replay) test run)).peak_by_time

theorem log_test (one : u.reg (scratch 1)=.scalar 1) (log_ : Log u.heap (cursor u) ps) :
    hidden.target u=some false := by
  have no : u.reg (scratch 0)≠.scalar 1 := by
    change cursor u≠_
    cases ps with
    | nil => rw [show cursor u=.nil from log_];simp
    | cons =>
      obtain ⟨i,_,eq,_⟩ := log_
      rw [eq];simp
  simp [hidden,Comparison.target,one,no]

end Recover

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
