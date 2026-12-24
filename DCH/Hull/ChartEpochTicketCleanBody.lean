module

public import DCH.Hull.ChartEpochTicketCleanSettlement
import Mathlib.Tactic

/-! Run all the pending deletions on the actual bank, then write the live report and the secondary commands. -/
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

def cleanBody : Code37 := .seq 0 Grove.Cleanup.program Owner.Solo.requeue
def cleanArm : Code37 := .seq 0 Owner.routeTree cleanBody
def Bank.cleanup (Y : Bank W) (miss : Code37) := handoff W.erase (Y.branchCases miss cleanArm)

def owed (b : Bill) := 7000*remaining b.point b.sets

theorem reserve_eq (xs : List Bill) : (xs.map Bill.reserve).sum =
    (xs.map owed).sum+13944*(xs.map Bill.reply).sum := by
  induction xs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons,List.sum_cons,ih,Bill.reserve,owed]
    omega

open Grove.Cleanup (time space)

set_option maxHeartbeats 850000 in
set_option maxRecDepth 4096 in
theorem Bank.Opened.clean (start : Y.Opened a p big live s frame c f scope A
    (keep:=StoredMarks a past)) (small : Owner.Solo.Short a p live) :
    let u := Slot.target a p live
    let after := (a.erase p big live).ret
    let report := Owner.revealed a p live
    let m := (Owner.Solo.changed a p big live).length
    ∃t b bs r,
      Y.LocalRun cleanBody s t (time report b bs+22*report.length+48*(j+1)+189*m+149)
        (s.size+space report b bs+5*m+2) ∧
      (∀i,(∀d,Y.saved d≠i) → t.extra i=s.extra i) ∧
      Y.Written a p big live s t frame c f scope A (StoredMarks after (Function.update past u r)) ∧
      Settlement a past p live r b bs ∧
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
  obtain ⟨node,x₀,X,mid,z₁,M,μ,out,block,b,bs,run,ptr,_,ready,kept,closed,receipt,archived,
    prior,_,_,_,_,_,_,tally,charge⟩ :=
    Grove.ArchivedForest.marked_runs forest route.path ok oc.start.ready.1 flags
  have receipt_ := receipt.arrival prior.thread
  have lines : Owner.removedLines a p live=(past (Slot.target a p live)).lines ∩ a.data.live :=
    forest.1.live _ (Slot.target_active a p live)
  rw [←lines] at receipt_
  obtain ⟨end_,next,rows,enqueue,done_⟩ :=
    Owner.Solo.requeue_runs route receipt_ ready kept names moved.ranks.tag small

  have combine := Routine.seq_runs 0 run enqueue
  obtain ⟨t,_,inline,same,count,hold⟩ := Y.callDesk_runs cleanBody s combine
  have size := run.output_size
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
  refine ⟨t,b,bs,block,⟨inline.runs.mono ?_ ?_,inline.result⟩,hold,?_,⟨forest.1,receipt.tally.1,tally,fun h => receipt.limits h⟩,by omega⟩
  · change _+1+(22*(Owner.revealed a p live).length+_+_+_)≤_
    omega
  · change mid.size≤s.size+_ at size
    change max (s.size+_) (mid.size+_+_)≤_
    omega
  refine ⟨v,addr,td,dir,table,ids,x,w,H,mate,r,book,g,k,y,inner,z,entry,moved,heap,away,
    safe,fleet,count.trans num,before,off,remote,names,_,route,hold,mid,node,M,μ,z₁,next,rows,
    ptr,tree.detached,receipt_,Owner.Solo.Unmoved.marked forest receipt,linked,
    ⟨archived,marks_⟩,kept,closed,?_⟩
  rw [same]
  exact done_

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
