module

public import DCH.Hull.ChartSlotPublishRebase
public import DCH.Hull.ChartSlotOwnerInsert
public import DCH.Hull.ChartSlotOwnerPinInsert
public import DCH.Hull.ChartLinePartition
import Mathlib.Tactic

/-! Translate the physical ticket contacts to the exact rank handles and writable cells used by promotion. -/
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

def desk (s : Bench) : Desk := s.base (R:=37) (K:=2)
def withBook (c : Config) (T : TicketBook) : Config := {c with tag:=T.tag,point:=T.decode}

theorem saved_handles (saved : Lines.Saved s t) :
    handles (ports (desk t))=handles (ports (desk s)) := by
  funext i
  fin_cases i
  · exact saved.level
  · exact saved.rank
  · exact saved.lo
  · exact saved.hi
  · exact saved.chain
  · exact saved.tail

theorem cell_directory (cells : Lines.Cells c T k book g)
    (read : ∀l∈storage c.registry,frame.lookup l=k.lookup l) {S : Finset Point}
    (inside : ∀q∈S,q∈T.domain) :
    Owner.Directory (withBook c T) g book frame S := by
  refine ⟨cells.injective.mono (fun q h => inside q h),?_,fun q h => (cells.all_ q (inside q h)).live⟩
  intro q h
  obtain ⟨on_,⟨row,rd,handle,_⟩,_⟩ := cells.all_ q (inside q h)
  have addr : Lines.name c T q∈storage c.registry := loc_mem _ on_ none
  exact ⟨row,(read _ addr).trans rd,handle⟩

theorem position_extend (old : Owner.Position v db g book) (ext : Preserves book book')
    (same : ∀q∈v.book.domain,f q=g q) : Owner.Position v db f book' := by
  intro i hi q hq
  obtain ⟨row,rd,head⟩ := old i hi q hq
  rw [same q (live_tickets v q (Owner.member (v:=v) (r:=i) hq))]
  exact ⟨row,ext _ _ rd,head⟩

theorem pins_extend (old : Owner.Pins v db g book m H d) (ext : Preserves book book')
    (same : ∀q∈v.book.domain,f q=g q) : Owner.Pins v db f book' m H d := by
  intro i hi q x hx
  obtain ⟨row,rd,head,addr⟩ := old i hi q x hx
  have active : x.point∈UpperChain (v.data.frame.epoch.head.blocks.get i).lines := by
    rw [← q.hull.points]
    exact List.mem_map_of_mem hx
  rw [same x.point (live_tickets v x.point (Owner.member (v:=v) (r:=i) active))]
  exact ⟨row,ext _ _ rd,head,addr⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
