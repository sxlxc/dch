module

public import DCH.Hull.ChartSlotPublishCarry
public import DCH.Hull.ChartSlotOwnerPinDispatch
import Mathlib.Tactic

/-! Following the historical ticket to the writable owner and then the incidence descriptor takes two reads. A live point guarantees initialized cut records. -/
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

def follow : Script 39 6 := .seq (.atom (.read 38 4 33)) (.atom (.read 33 4 33))

theorem Holds.cuts (old : Holds c v d db ids s m w H mate r book g td xs)
    (live : p∈v.data.live) : ∃fb,r=some fb := by
  cases h : r with
  | some fb => exact ⟨fb,rfl⟩
  | none =>
    have cuts := old.ranks.layout.cuts
    rw [h] at cuts
    obtain ⟨_,u,i,rd,_⟩ := old.ranks.layout.points p live
    rw [cuts.2.1] at rd
    simp at rd

theorem Holds.follow_runs (old : Holds c v d db ids s m w H mate r book g td xs)
    (one : TicketTree.Unique td v.book) (mem : a∈td.ids) (coord : td.coord a=p)
    (ptr : s.reg 38=.ptr a) (live : p∈v.data.live) :
    ∃t,(follow.code 0).Runs s t 3 s.size ∧ t.heap=s.heap ∧ t.reg 37=s.reg 37 ∧
      Layout c v d db ids (desk t) m w H mate r ∧ t.reg 33=incidence c p := by
  have connected := old.contacts.connection old.ranks.cells one mem coord (live_tickets v p live)
  obtain ⟨v',l,u,y,rd,back,read,handle,_⟩ := connected.cell
  let t := (s.put 33 (.ptr l)).put 33 (incidence c p)
  have ev : follow.exec s=some t := by
    simp [follow,Script.exec,Atom.exec,ptr,rd,back,read,handle,t,incidence,old.ranks.tag,Store.put]
  refine ⟨t,(follow.sound 0 ev).1,rfl,rfl,?_,rfl⟩
  exact old.ranks.layout.retag (fun _ _ => rfl) (fun _ h => ⟨h,rfl⟩)
    (by funext i;fin_cases i <;> rfl) rfl rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
