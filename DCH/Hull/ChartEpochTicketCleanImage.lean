module

public import DCH.Hull.ChartEpochTicketRootPending
public import DCH.Hull.ChartSlotArchiveFlags
public import DCH.Hull.ChartSlotGroveSwap
import Mathlib.Tactic

/-! Keep the membership flag in the same physical image as its archived occurrence. -/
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

def StoredMarks (a : State hs hp j) (past : Archived rep j) (im : BlockImage j) :=
  ArchivedForest a past im.dir im.table im.header im.blocks ∧
    ArchiveMarks a past im.dir im.rows im.blocks im.mate im.book im.owner

def AnyMarks (a : State hs hp j) (im : BlockImage j) := ∃past,StoredMarks a past im

theorem marks_erase (old : ArchiveMarks a past dir w H mate book name)
    (before : Grove.Postponed a past) (p : Point) (big live) (r : Outer.Block rep)
    (sub : r.lines⊆(past (Slot.target a p live)).lines.erase p) :
    ArchiveMarks (a.erase p big live).ret (Function.update past (Slot.target a p live) r)
      dir w H mate book name := by
  intro i hi q hq
  rw [(Slot.erase_order a p big live).1] at hi
  have prev : q∈(past i).lines ∧ q≠p := by
    by_cases hit : i=Slot.target a p live
    · subst i
      rw [Function.update_self] at hq
      exact ⟨(Finset.mem_erase.mp (sub hq)).2,(Finset.mem_erase.mp (sub hq)).1⟩
    rw [Function.update_of_ne hit] at hq
    exact ⟨hq,fun e => Finset.disjoint_left.mp
      (before.apart i hi _ (Slot.target_active a p live) hit) (e ▸ hq) (before.current live)⟩
  obtain ⟨base,x,card,row,rd,ptr,at_,off,found,link,present⟩ := old i hi q prev.1
  refine ⟨base,x,card,row,rd,ptr,at_,off,found,link,?_⟩
  rw [erased_live,Finset.mem_erase,and_iff_right prev.2]
  exact present

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
