module

public import DCH.Hull.ChartEpochTicketCleanStamp
public import DCH.Hull.ChartEpochTicketCleanQueue
public import DCH.Hull.ChartEpochTicketRootCycle
public import DCH.Hull.ChartEpochTicketLogQueue
public import DCH.Hull.ChartEpochTicketCleanPass
import Mathlib.Tactic

/-! Isolate the journal and the current block image including the log. -/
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

open Maintenance Perturb Filter
variable {η : ℝ}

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


open JoinDelete (inputsAt)
open Epoch.Group
variable {S T : Finset Point} {right : Bool} {live : p∈a.data.live}
  {scope : Option (Finset ℕ)}


open Slot.Primary.Grove (packet)
open Slot.Primary.Grove.Upward (reports prepaid)
open JoinDelete.ReplyPath (remaining)

open Slot.Primary.Grove (Archived tombstones)
open Slot.Primary.Grove.Cleanup (time space Bill)
variable {past : Archived rep j}

set_option maxRecDepth 4096 in
theorem Stamped.begin_logged (start : Stamped a s h c f A past)
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame)
    (big : 256≤j) (arg : Argument s p) (seen : Visible a p live)
    (high : ¬Owner.rankZero a p live) (small : Owner.Solo.Short a p live) :
    let target := Slot.target a p live
    let out := (a.erase p big live).ret
    let l := (Owner.Solo.prior a p live).length
    let report := Owner.revealed a p live
    let m := (Owner.Solo.changed a p big live).length
    ∃u after b bs r B fb head_,bank.loggedQueue.Runs (recordState s .nil) (recordState u head_)
        ((Epoch.Registry.rate+48)*(j+1)+8*j+35*l+189*m+255+time report b bs+22*report.length+34*bs.length)
        (s.size+cleanupRoom report b bs l m+bs.length) ∧
      u.heap=after ∪ frame ∧ after.Disjoint frame ∧ u.extra (operand 105 1)=c.root ∧
      Isolated out a.data.idx (emitErase a p big live).journal.ret u after c f B fb
        (WithLog out (Function.update past target r) head_ bs) ∧
      c.space after f≤c.space h f+cleanupRoom report b bs l m+bs.length ∧
      Settlement a past p live r b bs ∧ Taken past a p live r bs ∧
      time report b bs+22*report.length+((b::bs).map owed).sum+
        13834*report.length+13944*bs.length ≤ ((b::bs).map Bill.credit).sum+298 := by
  obtain ⟨scope,prior⟩ := start.stored
  obtain ⟨u,s₀,b,bs,r,head_,run,pending,regs,area,tally,taken,bill⟩ :=
    prior.logged_queue big live eq dis arg seen high small
  obtain ⟨after,_,_,_,_,_,_,_,_,_,heap,sep,same,_,_,_,_,_,cmds⟩ := pending
  have read : Preserves A.rows after := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,protect,_⟩ := cmds.original.queue
    exact protect.read
  have index : LocalIndex c after f a.data.idx (u.extra (operand 105 2)) A := by
    rw [protected_operands regs 2]
    exact start.index.move start.serving.read read (fun i hi => (same i hi).trans (area i hi))
  obtain ⟨B,fb,isolated⟩ := isolate cmds index
  refine ⟨u,after,b,bs,r,B,fb,head_,run,heap,sep,(protected_operands regs 1).trans start.root,
    isolated,?_,tally,taken,bill⟩
  rw [Nat.add_assoc]
  apply prior.equipped.growth eq heap sep cmds.original.joint.live
  rw [←Nat.add_assoc s.size]
  exact run.output_size

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
