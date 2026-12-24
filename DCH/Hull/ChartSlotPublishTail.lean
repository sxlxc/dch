module

public import DCH.Hull.ChartSlotEraseCommand
import Mathlib.Tactic

/-! Saved line addresses suffice to interpret the untouched journal tail after an incidence update or addition of a new page. -/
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
variable {b : Config} {ticket : Point → ℕ} {u : Word} {queue : List SCall}

structure SameLines (c b : Config) : Prop where
  tags : b.tag=c.tag
  old : ∀i,c.line i → b.line i ∧
    b.registry.nodes.address (.line i)=c.registry.nodes.address (.line i)

theorem SameLines.lines (keep : SameLines c b) (old : Packet.LineStack c w u ids) :
    Packet.LineStack b w u ids := by
  induction ids generalizing u with
  | nil => exact old
  | cons i ids ih =>
    obtain ⟨l,r,ptr,rd,hit,link,tail⟩ := old
    obtain ⟨now,same⟩ := keep.old _ hit
    exact ⟨l,r,ptr,rd,now,link.trans (congrArg Word.ptr same.symm),ih tail⟩

theorem SameLines.arcs (keep : SameLines c b) {xs} (old : Packet.ArcStack c w fb ticket u xs) :
    Packet.ArcStack b w fb ticket u xs := by
  induction xs generalizing u with
  | nil => exact old
  | cons x xs ih =>
    obtain ⟨l,r,ptr,rd,hit,link,keys,tail⟩ := old
    obtain ⟨now,same⟩ := keep.old _ hit
    refine ⟨l,r,ptr,rd,now,link.trans (congrArg Word.ptr same.symm),?_,ih tail⟩
    rw [keep.tags];exact keys

theorem SameLines.reports (keep : SameLines c b) {xs} (old : Stream.Input c w fb ticket u xs) :
    Stream.Input b w fb ticket u xs := by
  induction xs generalizing u with
  | nil => exact old
  | cons x xs ih =>
    obtain ⟨l,r,ptr,rd,keys,arcs,tail⟩ := old
    refine ⟨l,r,ptr,rd,?_,keep.arcs arcs,ih tail⟩
    rw [keep.tags];exact keys

theorem ReadyQueue.retag (old : ReadyQueue c w fb u queue) (keep : SameLines c b) :
    ReadyQueue b w fb u queue := by
  induction queue generalizing u with
  | nil => exact old
  | cons cmd queue ih =>
    obtain ⟨l,r,ptr,rd,args,tail⟩ := old
    refine ⟨l,r,ptr,rd,?_,ih tail⟩
    cases cmd with
    | erase i =>
      obtain ⟨now,same⟩ := keep.old _ args.2.2.2
      exact ⟨args.1,args.2.1.trans (congrArg Word.ptr same.symm),args.2.2.1,now⟩
    | publish ids rs =>
      refine ⟨args.1,keep.lines args.2.1,?_⟩
      rw [keep.tags];exact keep.reports args.2.2

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
