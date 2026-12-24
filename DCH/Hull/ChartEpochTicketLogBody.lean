module

public import DCH.Hull.ChartEpochTicketCleanSettlement
public import DCH.Hull.ChartEpochTicketCleanBody
public import DCH.Hull.ChartEpochTicketLogRoute
public import DCH.Hull.ChartSlotArchiveLogMarked
import Mathlib.Tactic

/-! Keep reclaimed point coordinates alongside the passport for the post-deletion forest. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

variable {scope : Option (Finset ℕ)}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
open Epoch.Group
variable {full : Bench} {after : Rows 6}


variable {cmd : SCall} {cs : List SCall} {links : Buckets.Lines.Links}
  {G : Driver K} {Y : Bank W} {idx : IndexState hp}

open Buckets (Fleet)
open IntervalTree.BucketMemory.Native (Joint Aligned Transition roomPeak roomCost)
open IntervalTree.BucketMemory (Valid Distinct)
variable {c : Config} {i l : ℕ} {f g : Fleet} {k : Rows 6} {r : Driver.Row}

open Buckets.Lines (Restored SeparateAt Returned Intact)
open BucketMemory.Native.Historical (Preserves)
variable {td : TicketTree.Directory} {xs : List ℕ}
  {w book z newBook outer inner : Rows 6}
  {H M : Rows 9} {mate next : ℕ→ℕ} {fb : Option FallbackRow} {A : ArchiveRows}
open JoinDelete (inputsAt)
variable {dir : JoinDelete.Physical.Directory} {table : Slot.Table (epochHeight j)}
  {ids : List ℕ} {x : Rows 6} {name : Point → ℕ}

open Slot.Primary
open SingletonEdit.Join (potential)
variable {big : 256≤j} {live : p∈a.data.live}


open Grove.Upward
open JoinDelete.ReplyPath (remaining)
variable {n price : ℕ} {ys : List (Finset Point)} {u : Memory K 6}


open Grove (Archived ArchivedForest)
open Grove.Cleanup (Bill)
variable {past : Archived rep j}

open Grove.Cleanup (time space Log Logged ledger)
def logBody : Grove.Cleanup.RecordCode := .seq 0 Grove.Cleanup.logged (Owner.Solo.requeue.bank 1)

def WithLog (a : State hs hp j) (past : Archived rep j) (head_ : Word) (bs : List Bill)
    (im : BlockImage j) := StoredMarks a past im ∧ Log im.rows head_ (bs.map Bill.point).reverse

theorem Bank.Housed.read_log {bs : List Bill} {head_ : Word}
    (delivered : Y.Housed a ⟨s.extra,h⟩ c f A (WithLog a past head_ bs)) (out_ : s.heap=h ∪ frame) :
    Y.Housed a ⟨s.extra,h⟩ c f A (StoredMarks a past) ∧ Log s.heap head_ (bs.map Bill.point).reverse := by
  obtain ⟨scope,v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,old,guard_,fleet,marks,logs⟩ := delivered
  refine ⟨⟨scope,v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,entry,old,guard_,fleet,marks⟩,
    logs.move ?_⟩
  intro i v rd
  have hit : h.lookup i=some v := old.ranks.read _ _ rd
  rw [out_,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hit),hit]

def Taken (past : Archived rep j) (a : State hs hp j) (p : Point) (live : p∈a.data.live)
    (block : Outer.Block rep) (bs : List Bill) :=
  (bs.map Bill.point).Nodup ∧ (bs.map Bill.point).toFinset=
    (past (Slot.target a p live)).lines.erase p \ block.lines

set_option maxHeartbeats 850000 in
set_option maxRecDepth 4096 in
theorem Bank.Opened.logged (start : Y.Opened a p big live s frame c f scope A
    (keep:=StoredMarks a past)) (small : Owner.Solo.Short a p live) :
    let u := Slot.target a p live
    let after := (a.erase p big live).ret
    let report := Owner.revealed a p live
    let m := (Owner.Solo.changed a p big live).length
    ∃t b bs r head_,
      (Y.callLogged logBody).Runs (recordState s .nil) (recordState t head_)
        (time report b bs+22*report.length+48*(j+1)+189*m+149+34*bs.length)
        (s.size+space report b bs+5*m+2+bs.length) ∧
      (∀i,(∀d,Y.saved d≠i) → t.extra i=s.extra i) ∧
      Y.Written a p big live s t frame c f scope A (WithLog after (Function.update past u r) head_ bs) ∧
      Settlement a past p live r b bs ∧ Taken past a p live r bs ∧
      time report b bs+22*report.length+((b::bs).map owed).sum+
        13834*report.length+13944*bs.length ≤ ((b::bs).map Bill.credit).sum+298 := by
  obtain ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,k,y,inner,z,entry,moved,heap,away,
    safe,fleet,num,before,off,remote,names,route,_⟩ := start
  have forest := route.keptImage.1
  have marks := route.keptImage.2
  obtain ⟨_,_,oc⟩ := route.ready.ranks
  have ok : Descent.Ready (desk (Y.gather s)) H mate z (book ∪ inner) :=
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
  obtain ⟨t,inline,same,count,hold⟩ := Y.callLogged_runs logBody s combine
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
    ⟨⟨archived,marks_⟩,logs.log.move done_.kept⟩,kept,closed,?_⟩
  · intro i hi target
    obtain ⟨k,Y,ptr,prior,at_,_⟩ := Grove.ArchivedForest.read forest hi
    have after_ := (receipt.other prior
      (forest.1.apart _ hi _ (Slot.target_active a p live) target)).current
    exact ⟨k,Y,ptr,at_,after_.thread,⟨after_.hull.chain,
      after_.hull.points.trans (forest.1.hull i hi).symm,after_.hull.handles⟩,
      after_.count,after_.vertical⟩
  rw [same]
  exact done_

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
