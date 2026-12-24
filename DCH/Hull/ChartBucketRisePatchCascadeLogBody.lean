module

public import DCH.Hull.ChartBucketRisePatchCascadeArenaEpoch
public import DCH.Hull.ChartEpochTicketLogErase
import Mathlib.Tactic

/-! Construct the cleanup log in the same run that prepares the deletion journal. The continuation still receives the protected archive and the exact physical command queue. -/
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


set_option maxHeartbeats 850000 in
set_option maxRecDepth 4096 in
theorem logged_queued {scope : Option (Finset ℕ)} (start : bank.Opened a p big live s frame c f scope A
    (keep:=Shared own q (StoredMarks a past))) (small : Owner.Solo.Short a p live)
    (source : (frozen c f own).keys⊆A.rows.keys) (cut : A.fallback=some fb) :
    let u := Slot.target a p live
    let after := (a.erase p big live).ret
    let report := Owner.revealed a p live
    let m := (Owner.Solo.changed a p big live).length
    ∃t b bs r head_,
      (bank.callLogged logBody).Runs (recordState s .nil) (recordState t head_)
        (time report b bs+22*report.length+48*(j+1)+189*m+149+34*bs.length)
        (s.size+space report b bs+5*m+2+bs.length) ∧
      (∀i,(∀d,bank.saved d≠i) → t.extra i=s.extra i) ∧
      bank.Written a p big live s t frame c f scope A (Queued t c (emitErase a p big live).journal.ret
        own q fb (WithLog after (Function.update past u r) head_ bs)) ∧
      Settlement a past p live r b bs ∧ Taken past a p live r bs ∧
      time report b bs+22*report.length+((b::bs).map owed).sum+
        13834*report.length+13944*bs.length ≤ ((b::bs).map Bill.credit).sum+298 := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,k,y,inner,z,entry,moved,heap,away,
    safe,fleet,num,before,off,remote,names,route,_⟩ := start
  have forest := route.keptImage.1.1
  have marks := route.keptImage.1.2
  obtain ⟨_,_,oc⟩ := route.ready.ranks
  have ok : Descent.Ready (desk (bank.gather s)) H mate z (book ∪ inner) :=
    ⟨route.split,route.apart,oc.start.data.heap,route.ready.ranks.release⟩
  have grown := outside_more route.kept H mate
  have flags := (marks.target forest.1 moved.ranks before p live).keep grown (Finset.Subset.refl _)
  obtain ⟨node,x₀,X,mid,z₁,M,μ,out,head_,block,b,bs,run,logs,ptr,_,ready,kept,closed,receipt,archived,
    prior,_,_,_,_,_,_,tally,charge⟩ :=
    Grove.ArchivedForest.logged_runs forest route.path ok oc.start.ready.1 flags
  have receipt_ := receipt.arrival prior.thread
  have lines : Owner.removedLines a p live=(past (Slot.target a p live)).lines ∩ a.data.live :=
    forest.1.live _ (Slot.target_active a p live)
  rw [←lines] at receipt_
  obtain ⟨end_,next,rows,enqueue,done_⟩ :=
    Owner.Solo.requeue_runs route receipt_ ready kept names moved.ranks.tag small

  have combine := Routine.seq_runs 0 run (Owner.Solo.requeue.bank_runs (fun _ : Fin 1 => head_) enqueue)
  obtain ⟨t,inline,same,count,hold⟩ := bank.callLogged_runs logBody s combine
  have size : mid.size≤s.size+_+bs.length := run.output_size
  have current := marks_erase marks forest.1 p big live block receipt.tally.1
  obtain ⟨_,_,_,_,_,_,planted⟩ := done_.planted
  have marks_ := ((current.kept ((grown.trans kept).trans
    (outside_more done_.kept M μ))).planted planted)
  obtain ⟨L,tree,_⟩ := receipt.covered
  have linked : Owner.Solo.LinkedRoot M node := by
    intro X h
    rw [←Grove.Prepare.Operand.Index.same_cells tree.current.thread h]
    exact tree.current.vertical
  have bal := receipt.balance
  rw [←lines] at bal
  have replies : ((b::bs).map Bill.reply).sum=(Owner.revealed a p live).length+bs.length := by
    rw [List.map_cons,List.sum_cons,show b.reply=(Grove.packet (past (Slot.target a p live)).lines p).length by
      rw [Bill.reply,receipt.input,receipt.point]]
    exact bal.symm
  rw [reserve_eq,replies] at charge
  obtain ⟨_,_,_,trace_,_⟩ := receipt.trace
  refine ⟨t,b,bs,block,head_,inline.mono ?_ ?_,hold,?_,⟨forest.1,receipt.tally.1,tally,fun h => receipt.limits h⟩,trace_.taken,by omega⟩
  · change _+1+(22*(Owner.revealed a p live).length+_+_+_)≤_
    omega
  · change max (s.size+_+_) (mid.size+_+_)≤_
    omega
  refine ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,k,y,inner,z,entry,moved,heap,away,
    safe,fleet,count.trans num,before,off,remote,names,_,route,hold,mid,node,M,μ,z₁,next,rows,
    ptr,tree.detached,receipt_,?_,linked,
    ⟨⟨⟨⟨archived,marks_⟩,logs.log.move done_.kept⟩,?_⟩,?_⟩,kept,closed,?_⟩
  · intro i hi target
    obtain ⟨k,Y,ptr,prior,at_,_⟩ := Grove.ArchivedForest.read forest hi
    have after_ := (receipt.other prior
      (forest.1.apart _ hi _ (Slot.target_active a p live) target)).current
    exact ⟨k,Y,ptr,at_,after_.thread,⟨after_.hull.chain,
      after_.hull.points.trans (forest.1.hull i hi).symm,after_.hull.handles⟩,
      after_.count,after_.vertical⟩
  · have mod_ := Repointed.of_split before done_.ready.heap done_.ready.dis planted.keys
    exact shared_repointed source route.keptImage.2 safe fleet heap mod_
  · change ReadyQueue c (fixedRows M rows μ) fb (t.reg (slot (bank.saved 19))) _
    have eq : r=fb := Option.some.inj (safe.cut _ cut)
    rw [←eq,←bank.private_ 19 (by decide) (by decide) (by decide)]
    change ReadyQueue _ _ _ ((desk (bank.gather t)).reg 19) _
    rw [same]
    exact done_.queued
  · rw [same]
    exact done_

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
