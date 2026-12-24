module

public import DCH.Hull.ChartSlotPublishRegistered
public import DCH.Hull.ChartLineCarry
import Mathlib.Tactic

/-! The six handles and three persistent registers suffice after an insertion in the ticket tree. All other argument registers may have changed. -/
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

structure Holds (c : Config) (v : Tagged hs hp j) (d : JoinDelete.Physical.Directory)
    (db : Slot.Table (epochHeight j)) (ids : List ℕ) (s : Bench) (m w : Rows 6)
    (H : Rows 9) (mate : ℕ → ℕ) (r : Option FallbackRow) (book : Rows 6)
    (g : Point → ℕ) (td : TicketTree.Directory) (xs : List ℕ) : Prop where
  ranks : Placed c v d db ids s m w H mate r book g
  separate : Lines.Outside c s.heap w book td xs
  contacts : Lines.Contacts v.book s.heap g td

structure Retained (s t : Bench) : Prop where
  same : handles (ports (desk t))=handles (ports (desk s))
  top : t.reg 35=s.reg 35
  bottom : t.reg 36=s.reg 36
  number : t.reg 37=s.reg 37

theorem Holds.move (old : Holds c v d db ids s m w H mate r book g td xs)
    (kept : Retained s t) (eq : t.heap=k ∪ frame)
    (ext : Registry.Uptake s.heap k xs ys td te) :
    Holds c v d db ids t m w H mate r book g te ys := by
  obtain ⟨safe,read⟩ := old.separate.transport ext eq
  obtain ⟨stored,cells,ranks⟩ := Lines.move_stored old.ranks.stored old.ranks.cells old.ranks.read read
  have prior : Preserves k t.heap := by rw [eq];exact First.retain _ _
  refine ⟨⟨?_,old.ranks.tag,?_,ranks,old.ranks.off,old.ranks.apart,old.ranks.old,cells,stored,old.ranks.names⟩,
    safe,(old.contacts.keep ext).more prior⟩
  · exact old.ranks.layout.retag (fun _ _ => rfl) (fun _ h => ⟨h,rfl⟩)
      kept.same kept.top kept.bottom
  · rw [kept.number];exact old.ranks.count

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
