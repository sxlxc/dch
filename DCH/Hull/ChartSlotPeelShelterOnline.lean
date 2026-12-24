module

public import DCH.Hull.ChartSlotGroveIndexFull
public import DCH.Hull.ChartSlotPeelShelterLinked
import Mathlib.Tactic

/-! Transport live bridge fields on both private caches through a suspended parent call. -/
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
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

open SingletonEdit (Counted)
open SingletonEdit.Upper (scope)
open SingletonEdit.Patch (Installed)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload firstWord ptr headAddr)
open Merger.Physical.SharedHandle (base_copy)

variable {pre post Xs Ys : List Merger.Physical.Cell} {ls : List Point}

open Merger.Physical.BridgeCode (Script Atom ops)
variable {Y E F : List Merger.Physical.Cell}


namespace Operand
open Merger.Physical.SourceSplice (setField set_keys set_read Links nextAt nextAt_head links_append lastWord_head)
open Wire (marked Scanned marked_read)
open Merger.Physical.SharedHandle.Retained (read_live)

variable {c : Store 16 9} {lo hi : Word}




open JoinDelete.Physical
open JoinDelete.Physical.ForkPath.Borrowed
open JoinDelete (inputsAt)
open Merger.Physical (Base)


local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)

namespace Index

open Merger.Physical.SharedHandle (Owners)
open Merger.Physical.SharedHandle.Creation (Ready)
open Merger.Physical.SharedHandle.Alignment (Item)
open Merger.Physical.BridgeCode (assign)
open Wire (Fixed Begun Scanned)
variable {m : FingerTree.Code.Memory} {I : Merger.Inputs} {entries : List Merger.Physical.SharedHandle.Alignment.Item}
    {P Q : List Vertex}


open Merger.Physical.BridgeCode (Doubly Incoming)
variable {first : Word}
structure LinkedNow (H : Rows 9) (I : Merger.Inputs) (loc : Point → ℕ) : Prop where
  near : Doubly H (I.visible.map loc)
  bridges : Incoming H I loc

theorem LinkedNow.copy (ok : LinkedNow H I loc)
    (same : ∀p∈I.visible,∀f : Fin 9,f≠4 →
      FingerTree.Code.read J (loc p) f=FingerTree.Code.read H (loc p) f) :
    LinkedNow J I loc := by
  have read (j) (hj : j∈I.visible.map loc) (f : Fin 9) (ne : f≠4) :
      FingerTree.Code.read J j f=FingerTree.Code.read H j f := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    exact same p hp f ne
  refine ⟨⟨ok.near.forward.copy (fun j h => read _ h _ (by decide)),
    ok.near.backward.copy (fun j h => read _ (List.mem_reverse.mp h) _ (by decide))⟩,?_⟩
  intro q hq
  obtain ⟨previous,old,rule⟩ := ok.bridges _ hq
  exact ⟨previous,(same q hq _ (by decide)).trans old,rule⟩

def Online (q : Wire.Mounted H J d S T A B i j child leaf root) :=
  LinkedNow J (inputsAt false S T) (locate q.fork.lowerCache.entries) ∧
  LinkedNow J (side (S∪T)) (locate q.fork.upperCache.entries)

theorem lowStored (active : Online v.pair) (pending : Dormant v s.heap w) :
    let c := v.pair.fork.lowerCache
    Compact.Stored d v.pair.fork.childDir c.l c.r c.a c.b v.before
      (locate c.entries) s.heap := by
  have ready := pending.lower_ready
  have linked : LinkedNow s.heap v.before (locate v.pair.fork.lowerCache.entries) := by
    apply active.1.copy
    intro q hq f ne
    exact pending.records _ (v.pair.private_ (List.mem_append_left _ (private_addr ready
      (List.mem_map_of_mem hq)))) f (.inl ne)
  exact ⟨⟨⟨_,ready.indexed⟩,v.lower_bases,linked.near,linked.bridges⟩,pending.lower_clean⟩

theorem highStored (active : Online v.pair) (pending : Dormant v s.heap w) (low : Lower v s t skipped loc) :
    let c := v.pair.fork.upperCache
    Compact.Stored d v.pair.fork.topDir c.l c.r c.a c.b (side v.lines)
      (locate c.entries) t.heap := by
  have ready := upper_ready pending low
  have linked : LinkedNow t.heap (side v.lines) (locate v.pair.fork.upperCache.entries) := by
    apply active.2.copy
    intro q hq f ne
    have own := private_addr ready (List.mem_map_of_mem hq)
    exact (congrFun (lower_upper pending low own) f).trans
      (pending.records _ (v.pair.private_ (List.mem_append_right _ own)) f (.inl ne))
  exact ⟨⟨⟨_,ready.indexed⟩,v.upper_bases,linked.near,linked.bridges⟩,upper_clean pending low⟩

end Index
end Operand
end Prepare
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
