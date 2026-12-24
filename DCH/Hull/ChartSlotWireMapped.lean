module

public import DCH.Hull.ChartSlotWireMountedTables
public import DCH.Hull.ChartSlotRename
import Mathlib.Tactic

/-! Transport both source tables through the address injection used by the packed heap translator. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

open Descent (Protected)
open Merger.Physical (Cell)
variable {S T : Finset Point} {l r child leaf root dir : ℕ}
  {base node : ℕ} {rows : List ℕ}


open Merger.Physical.SharedHandle
open Merger.Physical.SharedHandle.Alignment
open Merger.Physical.SharedHandle.Creation (headers markWord)
open Lift (moved renamed_read renamed_thread)
variable {g : Names} {es : List Item} {I : Merger.Inputs} {p : Point}
  {regs : FingerTree.Code.Registers}

def grouped (g : Names) : Group → Group
  | .left a => .left (moved g a)
  | .right b => .right (moved g b)
  | .both a b => .both (moved g a) (moved g b)

def mapped (g : Names) (e : Item) : Item := ⟨grouped g e.group,g e.addr⟩

theorem primary (g : Names) (e : Item) :
    (mapped g e).group.primary.point=e.group.primary.point := by
  obtain ⟨v,_⟩ := e;cases v <;> rfl

theorem owners (g : Names) (z : Group) (side : Bool) :
    (grouped g z).owners.atSide side=(z.owners.atSide side).map (moved g) := by
  cases z <;> cases side <;> rfl

theorem origins (g : Names) (es : List Item) (side : Bool) :
    (es.map (mapped g)).filterMap (fun e => e.group.owners.atSide side)=
      (es.filterMap (fun e => e.group.owners.atSide side)).map (moved g) := by
  induction es with
  | nil => rfl
  | cons h es ih =>
    have step : (mapped g h).group.owners.atSide side=
        (h.group.owners.atSide side).map (moved g) := owners g _ side
    cases eq : h.group.owners.atSide side <;>
      simp only [List.map_cons,List.filterMap_cons,step,eq,Option.map_none,
        Option.map_some,ih]

theorem points (g : Names) (es : List Item) :
    (es.map (mapped g)).map (fun e => e.group.primary.point)=
      es.map (fun e => e.group.primary.point) := by
  rw [List.map_map]
  exact List.map_congr_left (fun e _ => primary _ _)

theorem shellAddrs (g : Names) (A B : List Cell) :
    addresses (A.map (moved g)) (B.map (moved g))=(addresses A B).map g := by
  rw [addresses,←List.map_append,List.map_map,addresses,List.map_map];rfl

theorem sourceAddrs (g : Names) (A : List Cell) :
    (A.map (moved g)).map Cell.addr=(A.map Cell.addr).map g := by
  rw [List.map_map,List.map_map];rfl

theorem baseAddrs (g : Names) (A : List Cell) :
    (A.map (moved g)).map Cell.base=(A.map Cell.base).map g := by
  rw [List.map_map,List.map_map];rfl

theorem handleAddrs (g : Names) (es : List Item) :
    (es.map (mapped g)).map Item.addr=(es.map Item.addr).map g := by
  rw [List.map_map,List.map_map];rfl

theorem mapped_mem (g : Names) (nd : (es.map (fun e => e.group.primary.point)).Nodup)
    {e : Item} (he : e∈es) :
    locate (es.map (mapped g)) e.group.primary.point=g (locate es e.group.primary.point) := by
  have ok : ((es.map (mapped g)).map (fun e => e.group.primary.point)).Nodup := by
    rw [points];exact nd
  have val := locate_mem ok (List.mem_map_of_mem he)
  rw [primary] at val
  rw [locate_mem nd he]
  exact val


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
