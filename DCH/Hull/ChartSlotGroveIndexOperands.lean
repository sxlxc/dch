module

public import DCH.Hull.ChartSlotGroveIndexPublished
import Mathlib.Tactic

/-! Source order and coordinate ownership survive substituting the actual updated child. -/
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

open JoinDelete (inputsAt)
open Merger.Physical (Cell)

structure Operands (d : JoinDelete.Physical.Directory) (S T : Finset Point)
    (A B : List Vertex) : Prop where
  left : A.map Cell.point=UpperChain S
  right : B.map Cell.point=UpperChain T
  lhs : ∀x∈A,x.base=d.base x.point
  rhs : ∀x∈B,x.base=d.base x.point

theorem child_layout
    (child : JoinVisibility.HullList d J (v.chosen.lines.erase p) Z) :
    Operands d (v.leftBlock.lines.erase p) (v.rightBlock.lines.erase p) (Left v Z) (Right v Z) := by
  have outside := v.outside
  unfold Layer.other at outside
  unfold Layer.chosen at child
  cases h : v.side <;> rw [h] at child outside
  · change p∉v.rightBlock.lines at outside
    rw [Finset.erase_eq_of_notMem outside]
    simp only [Left,Right,h,Bool.false_eq_true,ite_false]
    exact ⟨child.points,v.rhs.current.hull.points,child.handles,v.rhs.current.hull.handles⟩
  · change p∉v.leftBlock.lines at outside
    rw [Finset.erase_eq_of_notMem outside]
    simp only [Left,Right,h,ite_true]
    exact ⟨v.lhs.current.hull.points,child.points,v.lhs.current.hull.handles,child.handles⟩

theorem Operands.copied (shape : Operands d S T A B)
    (state : Compact.Stored d dir ll rr P Q (inputsAt false S T) loc J) :
    (P++Q).map Cell.base=(A++B).map Cell.base := by
  obtain ⟨_,idx⟩ := state.1.index
  refine Wire.base_order state.1.bases ?_ ?_
  · intro x hx
    exact (List.mem_append.mp hx).elim (shape.lhs x) (shape.rhs x)
  rw [List.map_append,List.map_append,idx.left,idx.right,shape.left,shape.right]
  rfl

theorem Operands.top (hull : JoinVisibility.HullList d J S A) : Operands d S ∅ A [] :=
  ⟨hull.points,SingletonEdit.Upper.empty.symm,hull.handles,by simp⟩

theorem Operands.matched {cache : Wire.SourcesAt J (inputsAt false S T) dir}
    (shape : Operands d S T A B) (sep : Disjoint S T)
    (down : Below J A B X)
    (published : ∀x∈X,Wire.Published J x.point node x.addr
      (Merger.Physical.SharedHandle.Alignment.locate cache.entries x.point) dir)
    (owned : ∀x∈X,Wire.word J x.addr 2=some (.ptr node)) :
    ∀x∈X,Wire.Matched J (pair A B) x ∧ Wire.word J x.addr 2=some (.ptr node) :=
  fun _ hx =>
    ⟨Index.matched cache sep (published _ hx).handleAt shape.left shape.right (down _ hx),owned _ hx⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
