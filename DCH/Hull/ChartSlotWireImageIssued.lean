module

public import DCH.Hull.ChartSlotWireImage
import Mathlib.Tactic

/-! Read the persistent join state from the two executed merger calls. -/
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


open Merger.Physical.SharedHandle.Alignment (Item addresses locate)
open JoinDelete (inputsAt)
variable {I : Merger.Inputs} {regs : FingerTree.Code.Registers}

theorem Wired.hidden (q : Wired H K d S T A B l r child leaf root) {Y : List Cell}
    (c : JoinFork.Cache H q.intermediate I dir Y)
    (old : JoinFork.Origins d c)
    (sub : ∀i∈c.rows,i∈q.fork.lowerCache.rows++q.fork.upperCache.rows) :
    ∀p∈I.points,p∉I.visible → word K (locate c.entries p) 5=some .nil := by
  intro p hp off
  obtain ⟨e,he,_,addr⟩ := handle_mem c.ready hp
  have inside : locate c.entries p∈c.rows := List.mem_append_right _ (by rw [addr];exact List.mem_map_of_mem he)
  have prev := Merger.Physical.SourceSplice.Extends.read c.after_ (old.hidden p hp off)
  rw [word,FingerTree.Code.read,q.unchanged (sub _ inside)]
  exact prev

noncomputable def Wired.image (q : Wired H K d S T A B l r child leaf root) :
    Image H K d S T A B l r child leaf root where
  childDir := q.fork.childDir
  topDir := q.fork.topDir
  lower := q.fork.lower
  upper := q.fork.upper
  lowerLevel := q.lowerLevel
  parent := q.parent
  extractor := q.extractor
  lowerHull := ⟨q.lowerLevel.level.cells,q.fork.lowerHull.points,q.fork.lowerHull.handles⟩
  upperHull := ⟨q.parent.level.cells,q.fork.upperHull.points,q.fork.upperHull.handles⟩
  lowerCache :=
    let c := q.fork.lowerCache
    ⟨c.retained.regs,c.l,c.r,c.a,c.b,c.entries,q.lower_ready,
      q.hidden c q.fork.lowerOrigins (fun _ h => List.mem_append_left _ h)⟩
  upperCache :=
    let c := q.fork.upperCache
    ⟨c.retained.regs,c.l,c.r,c.a,c.b,c.entries,q.upper_ready,
      q.hidden c q.fork.upperOrigins (fun _ h => List.mem_append_right _ h)⟩
  ownsNodes := q.fork.ownsNodes
  disjointLevels := q.fork.disjointLevels
  headerApart := q.fork.headerApart
  cacheApart := q.fork.cacheApart
  cacheSeparate := q.fork.cacheSeparate
  lowerCopy := q.lowerCopy
  upperCopy := q.upperCopy
  low := q.low
  high := q.high
  lowAddress := fun _ h => q.location_low h
  highAddress := fun _ h => q.location_high h


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
