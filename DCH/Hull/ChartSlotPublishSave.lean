module

public import DCH.Hull.ChartSlotPublishFrame
import Mathlib.Tactic

/-! The publication code saves five rank handles above the writer bank. Two further words hold the constant cuts. -/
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


abbrev Desk := PointerMachine.Store (35+2) 6
abbrev Code37 := Routine (35+2) 6
abbrev Note := Script (35+2) 6

def entryPanel (s : Desk) : Panel := s.base (R:=35) (K:=2)
def ports (s : Desk) := panel (entryPanel s)
def writerBank (s : Desk) : Writer.Bank := s.base (R:=26) (K:=11)

def saveRanks : Note := ops [.assignment (.copy 5 26),
  .assignment (.copy 10 27),
  .assignment (.copy 12 28),
  .assignment (.copy 13 29),
  .assignment (.copy 14 30),
  .assignment (.copy 19 21),
  .assignment (.copy 35 23),
  .assignment (.copy 36 24),
  .assignment (.copy 25 15)]
def savedRanks (s : Desk) : Desk :=
  (((((((((s.put 26 (s.reg 5)).put 27 (s.reg 10)).put 28 (s.reg 12)).put 29 (s.reg 13)).put 30 (s.reg 14)).put 21 (s.reg 19)).put 23 (s.reg 35)).put 24 (s.reg 36)).put 15 (s.reg 25))

def returnRanks : Note := ops [.assignment (.copy 26 5),
  .assignment (.copy 27 10),
  .assignment (.copy 28 12),
  .assignment (.copy 29 13),
  .assignment (.copy 30 14),
  .assignment (.copy 15 25),
  .assignment (.copy 16 19)]
def restoredRanks (s : Desk) : Desk :=
  (((((((s.put 5 (s.reg 26)).put 10 (s.reg 27)).put 12 (s.reg 28)).put 13 (s.reg 29)).put 14 (s.reg 30)).put 25 (s.reg 15)).put 19 (s.reg 16))

structure Shelved (s t : Desk) : Prop where
  level : t.reg 26=s.reg 5
  root : t.reg 27=s.reg 10
  lo : t.reg 28=s.reg 12
  hi : t.reg 29=s.reg 13
  rel : t.reg 30=s.reg 14
  top : t.reg 35=s.reg 35
  bottom : t.reg 36=s.reg 36

theorem shelved (s : Desk) :
    (saveRanks.code 0).Runs s (savedRanks s) 18 s.size ∧ Shelved s (savedRanks s) :=
  ⟨(saveRanks.sound 0 (show saveRanks.exec s=some (savedRanks s) from rfl)).1,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem restored (s : Desk) :
    (returnRanks.code 0).Runs s (restoredRanks s) 14 s.size :=
  (returnRanks.sound 0 (show returnRanks.exec s=some (restoredRanks s) from rfl)).1

theorem Shelved.saved {s t : Desk} (keep : Shelved s t) :
    Saved (ports s) (ports (restoredRanks t)) :=
  ⟨keep.level,keep.root,keep.lo,keep.hi,keep.rel⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
