module

public import DCH.Hull.ChartBucketRisePatchCascadeCreditInsert
public import DCH.Hull.ChartBucketRisePatchCascadeCreditInput
public import DCH.Hull.ChartBucketRisePatchTicketSplitCommand
import Mathlib.Tactic

/-! Invoke the editing routines from the public update registers, preserving the read-only query interface. -/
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


set_option maxRecDepth 4096

def cascadeCommand (del : Bool) := if del then cascadeRemove else cascadeInsert
def cascadeWrite (del : Bool) := RegisterMap.program (cascadeCommand del) (editLayout (width+slots_) 26)

def cascadeCost (hs : Merger.Spec ops rep φ C) (N M j n : ℕ) (del : Bool) :=
  if del then cascadeBase hs N M j+perPath n else (priceMultiple M*insertRate hs (cascadeRate N M) M+18)*(j+1)

def cascadeTotal (hs : Merger.Spec ops rep φ C) (N M j n : ℕ) (xs : List Request) :=
  (xs.map fun r => cascadeCost hs N M j n r.1).sum

theorem cascade_lift_step (run : (cascadeCommand del).Runs (work (enter u p)) wide n ((work (enter u p)).size+n)) :
    ∃v,(cascadeWrite del).Runs (enter u p) v n (u.size+n) ∧
      v.heap=wide.heap ∧ (work v).extra=wide.extra := by
  obtain ⟨v,step,heap,regs⟩ := ChartIndex.edit_runs (cascadeCommand del) (enter u p) run
  rw [←work_extra] at regs
  exact ⟨v,step,heap,regs⟩

theorem cascade_write_run
    (old : MarkedEditor hs j (core u) frame past a fee)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (scope : DeferredEdits.Within a past R) (go : CascadeStep big n a R (del,p) b T) :
    ∃v fresh price time,
      (cascadeWrite del).Runs (enter u p) v time (u.size+time) ∧
      MarkedEditor hs j (core v) frame fresh b price ∧ DeferredEdits.Within b fresh T ∧
      time+cascadeCredit N M n b price fresh≤
        cascadeCredit N M n a fee past+cascadeCost hs N M j n del := by
  have ready := change (v:=enter u p) old rfl (kept ..)
  have arg := input u p
  unfold core at ready arg
  cases go with
  | add p room fresh absent =>
    obtain ⟨t,h,new_,price,time,run,_,_,done,_,same,paid⟩ :=
      ready.cascade_insert limit compareTime n p big room fresh arg
        (fun h => absent (scope.pending h))
    obtain ⟨v,step,heap,regs⟩ := cascade_lift_step (del:=false) (u:=u) (p:=p) run
    exact ⟨v,new_,price,time,step,from_write (v:=v) done heap regs,
      DeferredEdits.within_of_pending (by rw [same];exact scope.pending),paid⟩
  | erase p live permit =>
    obtain ⟨t,h,new_,price,time,run,_,_,done,_,less,paid⟩ :=
      ready.cascade_remove limit compareTime p big live arg permit
    have bound := (scope.remove big live less).shrink done.history
    rw [erased_live] at bound
    obtain ⟨v,step,heap,regs⟩ := cascade_lift_step (del:=true) (u:=u) (p:=p) run
    exact ⟨v,new_,price,time,step,from_write (v:=v) done heap regs,bound,paid⟩

end SplitSession


end Mutable
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
