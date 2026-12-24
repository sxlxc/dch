module

public import DCH.Hull.ChartSlotGroveDeferredMarked
public import DCH.Hull.ChartSlotPublishRegistered
public import DCH.Hull.ChartSlotPublishUnlink
import Mathlib.Tactic

/-! The owner points to the attached card while an insertion is live. A retired ticket can still have a shell on a hidden chain. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

open Buckets (Config)
variable {c : Config}

open IntervalTree.BucketMemory.Native.Historical (Preserves)
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {k z : Rows 6} {p : Point} {v : Tagged hs hp j}
  {fb : IntervalTree.Sentinels.Symbolic.RecordKeys.Row}


open Buckets
open Buckets.Lines (Bench Code39)
open IntervalTree.BucketMemory.Native (storage loc_mem)
variable {book book' : Rows 6} {g f : Point → ℕ} {T : TicketBook}
  {r : Option FallbackRow} {s t : Bench} {b : Config} {ln : Lines.Links}


variable {td te : TicketTree.Directory} {xs ys : List ℕ} {P : ℕ}
  {u : Bench} {q : Point} {charge : ℕ}
  {past : Grove.Archived rep j} {L : Finset Point} {K : Rows 9} {next : ℕ → ℕ}
  {d' : JoinDelete.Physical.Directory}

/-- The live register in an owner identifies the card hanging from the base. -/
def Latched (v : Tagged hs hp j) (d : JoinDelete.Physical.Directory)
    (w book : Rows 6) (g : Point → ℕ) :=
  ∀q∈v.data.live,∃base row,w.lookup (d.base q)=some base ∧
    book.lookup (g q)=some row ∧ row 2=base 5

def MarkedPoint (d : JoinDelete.Physical.Directory) (H : Rows 9) (w : Rows 6)
    (mate : ℕ → ℕ) (book : Rows 6) (g : Point → ℕ) (L : Finset Point) (q : Point) :=
  ∃base i card row,w.lookup (d.base q)=some base ∧ base 5=.ptr i ∧
    w.lookup i=some card ∧ Outside H mate i ∧ book.lookup (g q)=some row ∧
    card 3=row 4 ∧ (row 2=.ptr i ↔ q∈L)

def ArchiveMarks (v : Tagged hs hp j) (past : Grove.Archived rep j)
    (d : JoinDelete.Physical.Directory) (w : Rows 6) (H : Rows 9) (mate : ℕ → ℕ)
    (book : Rows 6) (g : Point → ℕ) :=
  ∀i∈v.data.frame.epoch.head.ranks.flatten,
    ∀q∈(past i).lines,MarkedPoint d H w mate book g v.data.live q

theorem MarkedPoint.kept (mark : MarkedPoint d H w mate book g L q)
    (keep : Kept H w mate K z next) : MarkedPoint d K z next book g L q := by
  obtain ⟨base,i,card,row,rd,ptr,attached,off,owner,link,eq⟩ := mark
  obtain ⟨u,at_,saved⟩ := keep.link _ _ rd
  obtain ⟨survived,away⟩ := keep.spare _ (Finmap.mem_of_lookup_eq_some attached) off
  exact ⟨u,i,card,row,at_,saved.trans ptr,survived.trans attached,away,owner,link,eq⟩

variable {cs : List Merger.Physical.Cell} {slot : Word}

theorem MarkedPoint.planted (mark : MarkedPoint d H w mate book g L q)
    (edit : Owner.Planted g cs slot book book') : MarkedPoint d H w mate book' g L q := by
  obtain ⟨base,i,card,row,rd,ptr,attached,off,owner,link,eq⟩ := mark
  obtain ⟨u,at_,same⟩ := edit.preserve owner
  exact ⟨base,i,card,u,rd,ptr,attached,off,at_,link.trans (same 4 (by decide)).symm,
    by rw [same 2 (by decide)];exact eq⟩

theorem ArchiveMarks.planted (marks : ArchiveMarks v past d w H mate book g)
    (edit : Owner.Planted g cs slot book book') : ArchiveMarks v past d w H mate book' g :=
  fun i hi q hq => (marks i hi q hq).planted edit

theorem ArchiveMarks.kept (marks : ArchiveMarks v past d w H mate book g)
    (keep : Kept H w mate K z next) : ArchiveMarks v past d z K next book g :=
  fun i hi q hq => (marks i hi q hq).kept keep

theorem ArchiveMarks.latched (marks : ArchiveMarks v past d w H mate book g)
    (post : Grove.Postponed v past) : Latched v d w book g := by
  intro q hq
  obtain ⟨a,_,_,b,rd,ptr,_,_,owner,_,eq⟩ :=
    marks _ (Slot.target_active v q hq) q (post.current hq)
  exact ⟨a,b,rd,owner,(eq.mpr hq).trans ptr.symm⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
