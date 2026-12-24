module

public import DCH.Hull.ChartSlotGroveSources
import Mathlib.Tactic

/-! The active roots and all hidden incoming fields are intact on a pending parent. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

open JoinDelete.Physical
open Merger.Physical.SharedHandle.Alignment (Item addresses)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload)

namespace Dormant
variable {v : Layer hs ranks d p H} (pending : Dormant v L w)
include pending

theorem dormant_hidden {I : Merger.Inputs} {dir : ℕ}
    (c : Wire.SourcesAt H I dir)
    (rows_ : ∀i∈c.rows,i∈v.pair.fork.lowerCache.rows++v.pair.fork.upperCache.rows) :
    ∀q∈I.points,q∉I.visible → Wire.word L (locate c.entries q) 5=some .nil := by
  intro q hq off
  obtain ⟨e,he,_,at_⟩ := Wire.handle_mem c.ready hq
  have member : locate c.entries q∈c.rows :=
    List.mem_append_right _ (by rw [at_];exact List.mem_map_of_mem he)
  exact (pending.private_ (rows_ _ member) 5).trans (c.hidden q hq off)

theorem lower_clean :
    ∀q∈v.before.points,q∉v.before.visible →
      Wire.word L (locate v.pair.fork.lowerCache.entries q) 5=some .nil :=
  pending.dormant_hidden v.pair.currentImage.lowerCache (fun _ hi => List.mem_append_left _ hi)

theorem upper_clean :
    let I := inputsAt false v.lines ∅
    ∀q∈I.points,q∉I.visible → Wire.word L (locate v.pair.fork.upperCache.entries q) 5=some .nil :=
  pending.dormant_hidden v.pair.currentImage.upperCache (fun _ hi => List.mem_append_right _ hi)

theorem thread {xs : List Merger.Physical.Cell} {node}
    (src : Thread H node xs)
    (head : node∈v.pair.issued.ownedRows) (cells : ∀i∈xs.map Merger.Physical.Cell.addr,i∈v.pair.issued.ownedRows) :
    Thread L node xs := by
  have incl (i) (hi : i∈node::xs.map Merger.Physical.Cell.addr) : i∈v.pair.issued.ownedRows :=
    (List.mem_cons.mp hi).elim (fun e => e.symm ▸ head) (cells _)
  have front := src.forward.copy (k:=L) (fun i hi => pending.records _ (incl i hi) 1 (.inl (by decide)))
  refine ⟨front,src.backward.copy
    (fun i hi => pending.records _ (incl i (by simpa using hi)) 8 (.inl (by decide))),
    src.unique,build_chain _ front.2 ?_⟩
  intro x hx
  have mem := cells _ (List.mem_map_of_mem hx)
  obtain ⟨ptr,coord⟩ := Merger.Physical.SourceSplice.Chain.hasPayload src.cells hx
  exact ⟨(pending.records _ mem 0 (.inl (by decide))).trans ptr,
    Merger.Physical.SharedHandle.base_copy coord (pending.coord x coord)⟩

theorem lowerLevel :
    JoinLevel.Root L v.child v.pair.fork.childDir v.leftNode v.rightNode v.pair.fork.lower := by
  have live := v.pair.header (i:=v.child) (by simp)
  exact ⟨(pending.header (by simp)).trans v.pair.lowerLevel.data,
    pending.thread v.pair.lowerLevel.level live (fun _ => v.pair.lower)⟩

theorem parent :
    JoinLevel.Root L v.root v.pair.fork.topDir v.child v.leaf v.pair.fork.upper := by
  have live := v.pair.header (i:=v.root) List.mem_cons_self
  exact ⟨(pending.header (by simp)).trans v.pair.parent.data,
    pending.thread v.pair.parent.level live (fun _ => v.pair.upper)⟩

end Dormant

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
