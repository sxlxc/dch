module

public import DCH.Hull.ChartSlotPeelShelterDelete
public import DCH.JoinDelete.ExtractorRouteCapacity
import Mathlib.Tactic

/-! Include all future merger calls in the initial cursor bound. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open JoinDelete.Physical
open Merger.Physical (Cell head Extends Base)
open Merger.Physical.SourceSplice (Thread Extends.read Chain.hasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open Cleanup (Bill Issued History)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {xs : List (Finset Point)} {work : ℕ}

open Prepare Prepare.Operand.Index
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SharedHandle.Creation (lookup_of_fields)
variable {G : Rows 9} {pool : Finset ℕ} {child leaf root : ℕ}
  {q : Wire.Mounted H J d S T A B i j child leaf root}

open JoinDelete.Physical.ExtractorGate.Paper.Refresh
open Merger.Physical.SourceSplice (Links nextAt build_chain chain_fields)
open PointerMachine.RecordFields
variable {a b c : ExtractorMove.Mem} {owner : ℕ}
open JoinDelete.Physical.ExtractorGate.Routed (Site)

open JoinLevel (allocated alloc alloc_runs)

open LocatorStack (Stack)
variable {bs : List Bill} {slots : Point → List ℕ}

open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open JoinDelete.Physical.ExtractorGate.Routed.Site (leafPoints added)
variable {prior : Point → List ℕ}

open Lift (moved renamed_read)
variable {g : Names}
open SingletonEdit (small)

open LocatorStack (BatchFrame region)
open JoinDelete.Physical.ExtractorGate.Routed (Site)
variable {first second : Site} {U : Finset Point}

open JoinDelete.Physical.ExtractorGate.Routed
variable {area : Rows 6} {last : ℕ → ℕ} {new_ : ExtractorMove.Mem}


open Upward (reports)
open JoinDelete.ReplyPath (remaining)
variable {ps : List Point}

open Arena (clearedRows clearedRows_lookup clearedRows_keys)
open Merger.Physical.SharedHandle (base_copy)
variable {front back : Site}

namespace Answer

def room (s : Machine) (S : Finset Point) (p : Point) (xs : List (Finset Point))
    (A : List Cell) (bs : List Bill) (lower third : ℕ) :=
  openSpace s S p xs+peak A bs+Site.capacityRate Books.rate*(1+(A.length+lower)+third)

private theorem initial (r : ℕ) : Site.startCap r+4≤Site.capacityRate r :=
  Nat.le_add_right _ _

theorem room_le {ans out} {Z : List Cell} {l r third : ℕ} {entry after : ExtractorMove.Mem}
    (wired : Site.Wired d entry l r third S T U (Y.length+Z.length) B.length
      slots a b c front back ans out)
    (hold : after.size=c.size) (eq : Y.length=X.length)
    {bound₀ : ℕ} (prior : bound₀≥entry.size)
    (dst : Site.Cursor)
    (left : dst.lower=front.movedTo after.heap) (right : dst.upper=back.movedTo after.heap)
    (size : dst.mem.size=after.size)
    (top : dst.peak≤bound₀+(Site.startCap Books.rate+4)*(1+(X.length+Z.length)+B.length)) :
    dst.room≤bound₀+Site.capacityRate Books.rate*(1+(X.length+Z.length)+B.length) := by
  have cap := wired.capacity (z:=after) hold.le
  rw [eq] at cap
  unfold Site.Cursor.room Site.Cursor.capacity
  rw [left,right,size]
  exact max_le
    (top.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
      (initial Books.rate)) _))
    (cap.trans (Nat.add_le_add_right prior _))
end Answer

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
