module

public import DCH.Hull.ChartBucketRisePatchTicketSplitPorts
import Mathlib.Tactic

/-! Execute a request on the same public register layout used by both query types. -/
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


set_option maxRecDepth 4096

theorem public_core (u : Desk) (i : Fin 9) : (core u).reg (port i)=u.reg (port i) := by
  rw [core,public_port]
  rfl

theorem input (u : Desk) (p : Point) : Argument (core (enter u p)) p := by
  change (core (enter u p)).reg (port 1)=_ ∧ (core (enter u p)).reg (port 2)=_
  rw [public_core,public_core]
  exact enter_arg u p

theorem core_heap (u : Desk) : (core u).heap=u.heap := rfl

theorem from_write (old : MarkedEditor hs j (narrow wide) frame past a fee)
    (heap : v.heap=wide.heap) (same : (work v).extra=wide.extra) :
    MarkedEditor hs j (core v) frame past a fee :=
  old.change (t:=core v) ((core_heap v).trans heap) (projected_extra same)

theorem change (old : MarkedEditor hs j (core u) frame past a fee)
    (heap : v.heap=u.heap) (same : (work v).extra=(work u).extra) :
    MarkedEditor hs j (core v) frame past a fee :=
  old.change (t:=core v) (by rw [core_heap,core_heap];exact heap) (projected_extra same)

theorem lift_step (run : (command del).Runs (work (enter u p)) wide n ((work (enter u p)).size+n)) :
    ∃v,(write del).Runs (enter u p) v n (u.size+n) ∧
      v.heap=wide.heap ∧ (work v).extra=wide.extra := by
  obtain ⟨v,step,heap,regs⟩ := ChartIndex.edit_runs (command del) (enter u p) run
  rw [←work_extra] at regs
  exact ⟨v,step,heap,regs⟩

theorem write_run
    (old : MarkedEditor hs j (core u) frame past a fee)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (scope : DeferredEdits.Within a past R) (go : SplitStep big n a R (del,p) b T) :
    ∃v fresh price time,
      (write del).Runs (enter u p) v time (u.size+time) ∧
      MarkedEditor hs j (core v) frame fresh b price ∧ DeferredEdits.Within b fresh T ∧
      time+splitCredit N M n b price fresh≤
        splitCredit N M n a fee past+cost hs (splitRate N M) M j n del := by
  have ready := change (v:=enter u p) old rfl (kept ..)
  have arg := input u p
  unfold core at ready arg
  cases go with
  | add p room fresh absent ok =>
    obtain ⟨t,h,new_,price,time,run,_,_,done,_,same,paid⟩ :=
      ready.split_insert limit compareTime n p big room fresh arg
        (fun h => absent (scope.pending h)) ok
    obtain ⟨v,step,heap,regs⟩ := lift_step (del:=false) (u:=u) (p:=p) run
    exact ⟨v,new_,price,time,step,from_write (v:=v) done heap regs,
      DeferredEdits.within_of_pending (by rw [same];exact scope.pending),paid⟩
  | erase p live permit =>
    obtain ⟨t,h,new_,price,time,run,_,_,done,_,less,paid⟩ :=
      ready.split_remove limit compareTime p big live arg permit
    have bound := (scope.remove big live less).shrink done.history
    rw [erased_live] at bound
    obtain ⟨v,step,heap,regs⟩ := lift_step (del:=true) (u:=u) (p:=p) run
    exact ⟨v,new_,price,time,step,from_write (v:=v) done heap regs,bound,paid⟩

end SplitSession

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
