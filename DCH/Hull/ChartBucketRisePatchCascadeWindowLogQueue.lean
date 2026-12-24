module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowLogBody
public import DCH.Hull.ChartBucketRisePatchCascadeLogQueue
import Mathlib.Tactic

/-! Bound both traversals of the active catalog by the rank budget and exact report length. -/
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
  {more : BlockImage j → Prop}


open Slot.Primary
open Grove (Archived ArchivedForest)
open Grove.Cleanup (time space Bill)
variable {past : Archived rep j} {big : 256≤j} {live : p∈a.data.live}


set_option maxRecDepth 4096 in
theorem Stored.begin_window_log
    (old : Stored a s own rest frame c f A q fb (Stamped a past))
    (p : Point) (big : 256≤j) (live : p∈a.data.live) (arg : Argument s p)
    (seen : Visible a p live) (high : ¬Owner.rankZero a p live) :
    let target := Slot.target a p live
    let out := (a.erase p big live).ret
    let report := Owner.revealed a p live
    ∃u after b bs r B head_,windowQueue.Runs (recordState s .nil) (recordState u head_)
        ((Epoch.Registry.rate+48)*(j+1)+1724*j+427+time report b bs+246*report.length+34*bs.length)
        (s.size+36*j+5+space report b bs+5*report.length+bs.length) ∧
      u.heap=after ∪ frame ∧ after.Disjoint frame ∧
      Buffer out a.data.idx (emitErase a p big live).journal.ret u after c f A B own q fb
        (WithWindowLog out (Function.update past target r) head_ bs) ∧
      Admission c c f (own ∪ rest) after ∧
      (∀i,u.extra (operand 105 i)=s.extra (operand 105 i)) ∧
      u.extra (degreeLane 105)=s.extra (degreeLane 105) ∧
      Settlement a past p live r b bs ∧ Taken past a p live r bs ∧
      time report b bs+22*report.length+((b::bs).map owed).sum+
        13834*report.length+13944*bs.length ≤ ((b::bs).map Bill.credit).sum+298 := by
  have eq : s.heap=(own ∪ rest) ∪ frame := by rw [Finmap.union_assoc];exact old.heap
  have dis : (own ∪ rest).Disjoint frame := (Finmap.disjoint_union_left ..).mpr
    ⟨((Finmap.disjoint_union_right ..).mp old.dis).2,old.ext⟩
  obtain ⟨scope,prior⟩ := old.housed
  obtain ⟨s₀,start,more,protected_,same,opened⟩ := prior.begin_window big live (fun _ h => h.1.2) eq dis arg seen high
  obtain ⟨u,b,bs,block,head_,path,hold,done_,tally,taken,bill⟩ := window_queued opened old.small old.cut
  have combined := Routine.seq_runs 0
    ((handoff wires.erase (bank.branchWith Owner.Marker.routeTree)).bank_runs (fun _ : Fin 1 => .nil) start) path
  have size := start.output_size
  obtain ⟨_,_,patch⟩ := Owner.Marker.visible_patch seen
  have retired := patch.retired
  have lim : rankBudget j≤j := (epoch_parameters big).2.2.2.1
  obtain ⟨after,_,_,_,_,_,_,_,_,_,heap,sep,area,_,_,_,_,_,cmds⟩ := done_.pending
  obtain ⟨B,buf⟩ := borrow_queue old.cut cmds.original
  have copied : ∀i,(∀l,bank.saved l≠i) → wires.Outside i →
      i≠wires.header.live → i≠wires.header.points → i≠wires.header.arena →
      u.extra i=s.extra i :=
    fun i hi ho hl hp ha => (hold i hi).trans (protected_ i hi ho hl hp ha)
  refine ⟨u,after,b,bs,block,B,head_,combined.mono ?_ ?_,heap,sep,buf,
    ⟨rfl,rfl,rfl,rfl,fun _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,
      fun i hi => (area i hi).trans (same i hi)⟩,
    protected_operands copied,protected_degree copied,tally,taken,bill⟩
  · rw [Nat.add_mul];omega
  · omega

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
