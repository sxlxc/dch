module

public import DCH.Hull.ChartGroupWriterExpand
public import DCH.Hull.ChartSlotTaggedResume
public import DCH.Hull.ChartRankParameters
import Mathlib.Tactic

/-! Writing reports extends the packed heap and advances its release head. The same five rank handles can enter the next update. -/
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


theorem outside_more (ext : Preserves w k) (H : Rows 9) (mate : ℕ → ℕ) :
    Kept H w mate H k mate := by
  refine ⟨fun i u rd => ⟨u,ext _ _ rd,rfl⟩,?_⟩
  intro i mem out
  obtain ⟨u,rd⟩ := Finmap.mem_iff.mp mem
  exact ⟨(ext _ _ rd).trans rd.symm,out⟩

structure Saved (s t : Host 24) : Prop where
  level : t.reg 5=s.reg 5
  root : t.reg 10=s.reg 10
  lo : t.reg 12=s.reg 12
  hi : t.reg 13=s.reg 13
  release : t.reg 14=s.reg 14

theorem Occupied.resume {s t : Host 24} (ok : Occupied v d db ids s m w frame H mate)
    (ext : Preserves w k) (rel : Slot.Release k (t.reg 25)) (keep : Saved s t) :
    Waiting v d db ids (handles t) m k H mate := by
  have eq : handles t=Function.update (handles s) 5 (t.reg 25) := by
    funext i
    fin_cases i
    · exact keep.level
    · exact keep.root
    · exact keep.lo
    · exact keep.hi
    · exact keep.release
    · rfl
  rw [eq]
  exact revision ok ext rel

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
