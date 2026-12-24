module

public import DCH.Hull.ChartSlotGroveIndexSoloSlice
import Mathlib.Tactic

/-! Recover the functional block after the terminal pair updates either a left or a right child. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

open Parametric
open Outer (Block)


variable {fresh out : Block rep}
local notation "lhs" => (v.leftBlock.lines.erase p)
local notation "rhs" => (v.rightBlock.lines.erase p)

theorem family_rejoin
    (q : Wire.Mounted J K d lhs rhs (Left v Z) (Right v Z)
      v.leftNode v.rightNode v.child v.leaf v.root) (index : Indexed q)
    (live : At d K (lhs∪rhs) v.root q.fork.upper)
    (child : Family hs ranks ∅ d J fresh v.nodeOf Z)
    (childSet : fresh.lines=v.chosen.lines.erase p)
    (weight : fresh.weight=v.chosen.weight)
    (sibling : OtherTree v J)
    (lines : out.lines=v.lines.erase p)
    (amount : out.weight=v.leftBlock.weight+v.rightBlock.weight) :
    ∃A,Family hs ranks ∅ d K out v.root A := by
  rw [Layer.lines,Finset.erase_union_distrib] at lines
  have split := sides v
  have outside := v.outside
  refine ⟨q.fork.upper,?_⟩
  cases h : v.side
  · have one : Family hs ranks ∅ d J fresh v.leftNode (Left v Z) := by
      simpa [Layer.nodeOf,Left,h] using child
    have two : Family hs ranks ∅ d J v.rightBlock v.rightNode (Right v Z) := by
      simpa [OtherTree,Layer.other,Right,pair,h] using sibling
    refine close_pair q index live split one two ?_ ?_ lines ?_ ?_
    · simpa [Layer.chosen,h] using childSet
    · exact (Finset.erase_eq_of_notMem (by simpa [Layer.other,h] using outside)).symm
    · rw [weight];simpa [Layer.chosen,h] using amount
    · rw [weight];simpa [Layer.chosen,h] using v.balanced
  · have one : Family hs ranks ∅ d J v.leftBlock v.leftNode (Left v Z) := by
      simpa [OtherTree,Layer.other,Left,pair,h] using sibling
    have two : Family hs ranks ∅ d J fresh v.rightNode (Right v Z) := by
      simpa [Layer.nodeOf,Right,h] using child
    refine close_pair q index live split one two ?_ ?_ lines ?_ ?_
    · exact (Finset.erase_eq_of_notMem (by simpa [Layer.other,h] using outside)).symm
    · simpa [Layer.chosen,h] using childSet
    · rw [weight];simpa [Layer.chosen,h] using amount
    · rw [weight];simpa [Layer.chosen,h] using v.balanced

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
