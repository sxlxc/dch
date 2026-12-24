module

public import DCH.Hull.ChartSlotPublishCarry
public import DCH.Hull.ChartLineFinish
import Mathlib.Tactic

/-! Restrict the rank, incidence and owner invariants to the owned heap after the program returns. -/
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

theorem WithLinks.trim (ok : WithLinks c v d db ids s m w H mate r book g ln)
    (kept : Retained s t) (cut : Lines.Restored c t.heap s.heap frame w book td xs) :
    WithLinks c v d db ids t m w H mate r book g ln ∧
    Lines.Outside c t.heap w book td xs := by
  obtain ⟨stored,cells,read⟩ := Lines.move_stored ok.stored ok.cells ok.read cut.read
  refine ⟨⟨?_,ok.tag,?_,read,ok.off,ok.apart,ok.old,cells,stored,ok.names⟩,cut.separate stored cells read⟩
  · exact ok.layout.retag (fun _ _ => rfl) (fun _ h => ⟨h,rfl⟩)
      kept.same kept.top kept.bottom
  · rw [kept.number];exact ok.count

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
