module

public import DCH.Hull.ChartSlotGrovePeerLast
public import DCH.Hull.ChartSlotGroveIndexEdited
import Mathlib.Tactic

/-! Re-establish the terminal child with its old weight, reserved rank addresses and an empty physical hull. -/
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


variable {Y E F : List Merger.Physical.Cell} {pt : Point}

open Merger.Physical.SharedHandle.Retained (read_live)

open Merger.Physical (Base)
open JoinDelete.Physical.JoinVisibility (HullList)
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SourceSplice (Extends.read)

open Merger.Physical.SharedHandle.Alignment (Item)
variable {I : Merger.Inputs} {dir : ℕ}

open Operand.Index

variable {e : Destination hs ranks d p K} {src dst : Descent.Machine}
open Merger.Physical.SourceSplice (setField)

theorem leaf_shape (tree : Family hs ranks ∅ d H l node X)
    (hit : x∈X) (last : Vertical H (d.base p) node x.addr 0) :
    Boundary ranks ∅ l H node X := by
  cases tree with
  | tip _ mem _ => exact mem
  | branch _ _ _ fork _ _ _ _ _ =>
    obtain ⟨_,_,_,_,_,down⟩ := (fork.high _ hit).1
    cases (Descent.Vertical.bottom last).end_.symm.trans down

theorem terminal_leaf (res : Replaced hs ranks d p H node x n src dst L e S) :
    Edited hs ranks d p L e.scene.prior L e.scene.nodeOf e.scene.chosen := by
  let next := ((BlockState.primary hs).erase e.scene.chosen p).ret
  have tree := e.scene.selected_tree
  have mem := leaf_shape tree e.scene.selected e.terminal
  have empty : next.lines=∅ := by
    change ((BlockState.primary hs).erase e.scene.chosen p).ret.lines=∅
    have set_ : ((BlockState.primary hs).erase e.scene.chosen p).ret.lines=e.scene.chosen.lines.erase p :=
      (BlockState.primary hs).erase_set _ _ e.scene.selected_point
    rw [set_,tree.line_leaf e.scene.selected e.terminal e.scene.selected_point,Finset.erase_singleton]
  have same : next.weight=e.scene.chosen.weight := (BlockState.eraseCall hs _ p).property.weight
  obtain ⟨front,back,count⟩ := leaf_words res
  refine ⟨[],.tip ⟨⟨⟨front,trivial⟩,⟨back,trivial⟩,by simp,trivial⟩,
    ⟨trivial,?_,by simp⟩,?_,fun _ h => (List.not_mem_nil h).elim⟩
    ⟨same.trans mem.unit,?_,by simp,mem.away,by simp,mem.controller.trans (prior_sound res).keys,
      by simp⟩ (Finset.empty_subset _)⟩
  · rw [empty]
    exact (Parametric.Outer.Catalog.empty_rep 1).1
  · simpa using count
  · rw [empty];simp

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
