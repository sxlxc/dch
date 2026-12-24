module

public import DCH.Hull.ChartSlotGroveIndexSeed
public import DCH.Hull.ChartSlotWireHeaderCreated
import Mathlib.Tactic

/-! Read back the initialized directory and source-header rows in both actual level creations. -/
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

variable {S T : Finset Point} {l r child leaf root : ℕ}

open Merger.Physical (Cell)

theorem cache_zero {I : Merger.Inputs} {dir : ℕ} {xs : List Vertex}
    (c : JoinFork.Cache H J I dir xs) (i : ℕ) (hit : i∈[dir,c.l,c.r]) :
    word J i 0=some .nil :=
  Merger.Physical.SourceSplice.Extends.read c.after_
    ((Merger.Physical.SharedHandle.Creation.Reset.created_blank c.ready c.call).2 i hit)

theorem Wired.lower_zero (q : Wired H K d S T A B l r child leaf root)
    (i : ℕ) (hit : i∈[q.fork.childDir,q.fork.lowerCache.l,q.fork.lowerCache.r]) :
    word K i 0=some .nil :=
  (q.edit.2.2 i 0 (by decide) (by decide)).trans (cache_zero q.fork.lowerCache i hit)

theorem Wired.upper_zero (q : Wired H K d S T A B l r child leaf root)
    (i : ℕ) (hit : i∈[q.fork.topDir,q.fork.upperCache.l,q.fork.upperCache.r]) :
    word K i 0=some .nil :=
  (q.edit.2.2 i 0 (by decide) (by decide)).trans (cache_zero q.fork.upperCache i hit)

theorem cache_empty {I : Merger.Inputs} {dir : ℕ} {xs : List Vertex}
    (c : JoinFork.Cache H J I dir xs) : word J dir 2=some .nil :=
  Merger.Physical.SourceSplice.Extends.read c.after_
    (Merger.Physical.SharedHandle.Creation.Reset.created_blank c.ready c.call).1

theorem Wired.lower_empty (q : Wired H K d S T A B l r child leaf root) :
    word K q.fork.childDir 2=some .nil := by
  have own : q.fork.childDir∈q.fork.lowerCache.rows :=
    List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  rw [word,FingerTree.Code.read,q.unchanged (List.mem_append_left _ own)]
  exact cache_empty q.fork.lowerCache

theorem Wired.upper_empty (q : Wired H K d S T A B l r child leaf root) :
    word K q.fork.topDir 2=some .nil := by
  have own : q.fork.topDir∈q.fork.upperCache.rows :=
    List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  rw [word,FingerTree.Code.read,q.unchanged (List.mem_append_right _ own)]
  exact cache_empty q.fork.upperCache

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
