module

public import DCH.Hull.ChartBucketRisePatchTicketSplitLoop
import Mathlib.Tactic

/-! From a warm command queue, return a stored index ready for its next transaction. -/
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


def splitFinish := Routine.seq (port 0) splitDriver.program
  (RegisterMap.program (resume wires).code (JournalAdapter.InPlace.Expanded.regs 105))

set_option maxRecDepth 4096 in
theorem Pending.split_finish
    (old : Pending a idx cs (narrow wide) own rest frame c f A q fb keep)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤j) (issued : Receipts a idx cs)
    (live : idx.tree.root≠.empty) (ok : Splittable a idx cs) (clean : Clean a idx cs)
    (last : a.data.idx=(batch a idx cs).ret.data) :
    let out := batch a idx cs
    ∃t next d g B work,
      splitFinish.Runs wide t work (wide.size+work) ∧
      t.heap=(next ∪ rest) ∪ frame ∧ (next ∪ rest).Disjoint frame ∧
      Stored a (narrow t) next rest frame d g B q fb keep ∧
      Layer mutableBase j a.data.idx a.book.tag (Arena.project (next ∪ rest)) d.root ∧
      a.data.idx.tree.root≠.empty ∧
      work+splitBalance M j d g a.data.idx≤splitBalance M j c f idx+
        supplement M a idx cs+(splitRate N M+21)*out.time+8 := by
  obtain ⟨v,start,heap,regs,flag⟩ := splitDriver.flag_runs wide
  obtain ⟨t,next,d,g,B,work,_,loop_,done,paid⟩ :=
    (old.move heap (projected_extra regs)).split_loop limit compareTime large issued live ok clean flag
  have run := Routine.seq_runs (port 0) start loop_
  rw [←last] at done paid
  obtain ⟨u,close,project⟩ := JournalAdapter.InPlace.Expanded.bank_runs t (resume_runs wires (narrow t))
  have complete := Routine.seq_runs (port 0) run close
  have stored : Stored a (narrow u) next rest frame d g B q fb keep := by
    rw [project];exact done.restart
  exact ⟨u,next,d,g,B,_,complete.peak_by_time,by rw [Finmap.union_assoc];exact stored.heap,
    done.external,stored,done.layer,by rw [last];exact batch_live a cs live,by omega⟩

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
