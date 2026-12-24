module

public import DCH.Hull.ChartEpochTicketDiscard
public import DCH.Hull.ChartEpochTicketRenew
import Mathlib.Tactic

/-! The live image of the actual owner bounds both peak allocation and the base deletion price, including a possible epoch rebuild. -/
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

variable {A : ArchiveRows}
variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

def reserve (j : ℕ) := 7+6*j^4
def charge (j : ℕ) := SecondaryHeader.epochPrice true (j^4)

theorem Prepared.allow {keep : BlockImage j → Prop} (old : Prepared a idx cs s h c f A keep) (l : ℕ) :
    let dest := idx.db.links.actual.owner l
    roomPeak f c.page dest≤reserve j ∧ roomCost f c.page true dest≤charge j := by
  obtain ⟨_,_,_,archive,_⟩ := old.data
  have before := archive.index
  dsimp only
  cases own : idx.db.links.actual.owner l with
  | none => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | some u =>
    have active : c.active u := before.joint.registry.room .actual l u own
    have cap := before.count_le active
    rw [old.registry.naming.2.2] at cap
    simp only [roomCost,roomPeak,Option.elim,before.points active]
    refine ⟨Nat.add_le_add_left (Nat.mul_le_mul_left 6 cap) 7,?_⟩
    exact Nat.add_le_add
      (Nat.mul_le_mul (Nat.mul_le_mul_left Incremental.ResidentBase.deleteRate
        (Nat.add_le_add_left cap 1)) (Rebuild.logBudget_mono cap))
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 cap) 20)

theorem Prepared.transfer {keep : BlockImage j → Prop} (old : Prepared a idx cs s h c f A keep) (same : t.extra=s.extra) :
    Prepared a idx cs t h c f A keep := by
  obtain ⟨registry,root,q,fb,cut,archive,stable,tail⟩ := old
  refine ⟨?_,?_,q,fb,cut,archive,?_,?_⟩ <;> rw [same] <;> assumption

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
