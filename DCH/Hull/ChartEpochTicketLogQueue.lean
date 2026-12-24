module

public import DCH.Hull.ChartEpochTicketCleanBody
public import DCH.Hull.ChartEpochTicketCleanQueue
public import DCH.Hull.ChartEpochTicketLogBody
import Mathlib.Tactic

/-! The positive-rank branch enters the packed erasure program with an empty log. -/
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

open Grove.Cleanup (time space)

def Bank.loggedQueue (Y : Bank W) : Routine (9+K+1) 6 :=
  .seq 0 ((handoff W.erase (Y.branchWith Owner.routeTree)).bank 1) (Y.callLogged logBody)

set_option maxRecDepth 4096 in
theorem Bank.Staged.logged_queue (big : 256≤j) (live : p∈a.data.live)
    (prior : Y.Staged a ⟨s.extra,h⟩ c f scope A (StoredMarks a past))
    (eq : s.heap=h ∪ frame) (dis : h.Disjoint frame) (arg : Argument s p)
    (seen : Visible a p live) (high : ¬Owner.rankZero a p live)
    (small : Owner.Solo.Short a p live) :
    let target := Slot.target a p live
    let after := (a.erase p big live).ret
    let l := (Owner.Solo.prior a p live).length
    let report := Owner.revealed a p live
    let m := (Owner.Solo.changed a p big live).length
    ∃u s₀ b bs r head_,
      Y.loggedQueue.Runs (recordState s .nil) (recordState u head_)
        ((Epoch.Registry.rate+48)*(j+1)+8*j+35*l+189*m+255+time report b bs+22*report.length+34*bs.length)
        (s.size+cleanupRoom report b bs l m+bs.length) ∧
      Y.PendingRoot a p big live s₀ u frame c f A
        (WithLog after (Function.update past target r) head_ bs) ∧
      (∀i,(∀d,Y.saved d≠i) → W.Outside i → i≠W.header.live → i≠W.header.points →
        i≠W.header.arena → u.extra i=s.extra i) ∧
      (∀i∈c.area f,s₀.heap.lookup i=h.lookup i) ∧
      Settlement a past p live r b bs ∧ Taken past a p live r bs ∧
      time report b bs+22*report.length+((b::bs).map owed).sum+
        13834*report.length+13944*bs.length ≤ ((b::bs).map Bill.credit).sum+298 := by
  obtain ⟨s₀,start,_,protected_,same,opened⟩ := prior.begin_tree_area big live eq dis arg seen high
  obtain ⟨u,b,bs,block,head_,path,hold,done_,tally,taken,bill⟩ := opened.logged small
  have combined := Routine.seq_runs 0
    ((handoff W.erase (Y.branchWith Owner.routeTree)).bank_runs (fun _ : Fin 1 => .nil) start) path
  have size := start.output_size
  refine ⟨u,s₀,b,bs,block,head_,combined.mono ?_ ?_,done_.pending,
    fun i hi ho hl hp ha => (hold i hi).trans (protected_ i hi ho hl hp ha),same,tally,taken,bill⟩
  · rw [Nat.add_mul];omega
  · unfold cleanupRoom;omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
