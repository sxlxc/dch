module

public import DCH.Hull.ChartBucketRisePatchCascadeCreditAction
import Mathlib.Tactic

/-! Fetch, dispatch and return for any-height publications, interleaved with locally clean erasures. -/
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



set_option maxRecDepth 4096 in
theorem Pending.cascade_loop
    (old : Pending a idx cs (narrow wide) own rest frame c f A q fb keep)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤j) (issued : Receipts a idx cs)
    (live : idx.tree.root≠.empty) (clean : Clean a idx cs)
    (flag : cascadeDriver.Guard wide) :
    let G := cascadeDriver
    let out := batch a idx cs
    ∃t next d g B work peak,
      G.loop.Runs wide t work peak ∧
      Pending a out.ret.data [] (narrow t) next rest frame d g B q fb keep ∧
      work+cascadeBalance M j d g out.ret.data≤cascadeBalance M j c f idx+
        priceMultiple M * supplement M a idx cs+(cascadeRate N M+21)*out.time+1 := by
  let G := cascadeDriver
  induction cs generalizing idx wide own c f A with
  | nil =>
    have stop : wide.extra cascadeDriver.cursor=.nil := (cascade_cursor wide).symm.trans old.registry.stop
    have no := flag.test
    simp only [stop,ne_eq,not_true_eq_false,decide_false] at no
    refine ⟨wide,own,c,f,A,1,wide.size,Routine.while_done no,old,?_⟩
    change 1+cascadeBalance M j c f idx≤_
    omega
  | cons cmd cs ih =>
    obtain ⟨i,row,t,next,d,g,B,work,peak,ptr,rd,kind,go,done,paid⟩ :=
      old.cascade_action flag limit compareTime large issued live clean
    have fetch := G.fetch_runs wide ptr (by
      change (narrow wide).heap.lookup i=_
      rw [old.heap,←Finmap.union_assoc];exact retain _ _ _ _ rd)
    have branch := G.dispatch_runs flag kind go
    obtain ⟨u,tail,mem,regs,active⟩ := G.flag_runs t
    have body_ := Routine.seq_runs (port 0) fetch (Routine.seq_runs (port 0) branch tail)
    obtain ⟨v,last,w,b,C',time,peak',loop_,fin,cost⟩ :=
      ih (done.move mem (projected_extra regs)) issued.tail (one_live a cmd live) clean.tail active
    have yes := flag.test
    simp only [ptr,ne_eq,reduceCtorEq,not_false_eq_true,decide_true] at yes
    have full := Routine.while_step yes body_ loop_
    refine ⟨v,last,w,b,C',work+21+time,_,full.mono (by omega) le_rfl,fin,?_⟩
    change work+21+time+cascadeBalance M j w b (batch a (one a idx cmd).ret.data cs).ret.data≤
      cascadeBalance M j c f idx+
        priceMultiple M * (item M (bookConfig a.book j) idx cmd+supplement M a (one a idx cmd).ret.data cs)+
        (cascadeRate N M+21)*((one a idx cmd).time+(batch a (one a idx cmd).ret.data cs).time)+1
    rw [Nat.mul_add,Nat.mul_add,Nat.add_mul]
    have positive := one_pos a idx cmd
    omega




def cascadeFinish := Routine.seq (port 0) cascadeDriver.program
  (RegisterMap.program (resume wires).code (JournalAdapter.InPlace.Expanded.regs 105))

set_option maxRecDepth 4096 in
theorem Pending.cascade_finish
    (old : Pending a idx cs (narrow wide) own rest frame c f A q fb keep)
    (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (large : 256≤j) (issued : Receipts a idx cs)
    (live : idx.tree.root≠.empty) (clean : Clean a idx cs)
    (last : a.data.idx=(batch a idx cs).ret.data) :
    let out := batch a idx cs
    ∃t next d g B work,
      cascadeFinish.Runs wide t work (wide.size+work) ∧
      t.heap=(next ∪ rest) ∪ frame ∧ (next ∪ rest).Disjoint frame ∧
      Stored a (narrow t) next rest frame d g B q fb keep ∧
      Layer mutableBase j a.data.idx a.book.tag (Arena.project (next ∪ rest)) d.root ∧
      a.data.idx.tree.root≠.empty ∧
      work+cascadeBalance M j d g a.data.idx≤cascadeBalance M j c f idx+
        priceMultiple M * supplement M a idx cs+(cascadeRate N M+21)*out.time+8 := by
  obtain ⟨v,start,heap,regs,flag⟩ := cascadeDriver.flag_runs wide
  obtain ⟨t,next,d,g,B,work,_,loop_,done,paid⟩ :=
    (old.move heap (projected_extra regs)).cascade_loop limit compareTime large issued live clean flag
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
