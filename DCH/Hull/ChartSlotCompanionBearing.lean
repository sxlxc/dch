module

public import DCH.Hull.ChartSlotCompanionVacant
import Mathlib.Tactic

/-! Expose the old extractor ownership and the current children from a real pair of indexed families. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
open PointerMachine HeapFrame JoinDelete JoinDelete.Physical ExtractorGate
open Merger.Physical (Cell Extends)
open Merger.Physical.SourceSplice (setField set_read set_keys Thread)
open Merger.Physical.SharedHandle (Creation.Ready)
open Merger.Physical.SharedHandle.Alignment (Item locate addresses)
open scoped Classical

variable {H K J L : Rows 9} {A B : List Cell} {d : JoinDelete.Physical.Directory}
  {S T : Finset Point} {l r child leaf root : ℕ} {m : ExtractorMove.Mem}
variable (q : Mounted H K d S T A B l r child leaf root)

open Merger.Physical (head Chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {X : List Cell} {s : ExtractorMove.Mem} {pivot : Cell}

open Grove.Prepare (PublicHeader)
variable {i : ℕ} {c : Cell}

open Grove.Prepare (PayloadAt TaggedRow)
open Grove.Prepare.Operand.Index (Indexed cache_address)
open JoinDelete.Physical.ForkPath (Detached Packet)
variable {p : Point} {w : Word} {ps : List Point}

open Paper
variable {a b : Tree} {send : Bool} {rep : Rows 9 → Tree → Prop}
  {budget : ℕ} {Q : Routine 16 9} {step : PhysicalStep Paper.Cache} {live : Point → Bool}

open Paper.Refresh (Placed Origin operation run_origin)
variable {cache : Paper.Cache} {table : Merger.LocatorTable} {f : Form}

open Lift (Start Kept reg directory)
open Lift.Companion (Packed native pin packed packed_runs withMarker)
variable {s_ : Lift.Companion.Packed 16} {arena frame : Rows 6} {heap : Rows 9}
  {mate : ℕ → ℕ} {g : Names}


open Lift.Companion (allocate allocated growing_allocate)
open Grove.Upward (readable External)
open PointerMachine.RecordFields
open FingerTree.Code.Link
variable {u v : Lift.Raw 26} {base : ℕ}

variable {t : Lift.Companion.Packed 16} {back : Rows 6} {next : ℕ → ℕ}

open Grove (Family)

variable {src : Driver}

open Grove Grove.Prepare Grove.Prepare.Operand.Index
open Parametric Kinetic
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rel : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rel φ C} {ranks : Finset ℕ}
  {x y : Cell} {node n : ℕ} {xs : List (Finset Point)} {work : ℕ}
  {before after_ : Descent.Machine} {last_ : Destination hs ranks d p K}
  {mid dst : ExtractorMove.Mem} {out : Block rel}

open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.SourceSplice (Extends.read)

variable {left right : Block rel} {Y : List Cell}

theorem empty_owner
    (pair : Mounted H K d left.lines right.lines A B l r child leaf root)
    (lhs : Family hs ranks ∅ d H left l A)
    (rhs : Family hs ranks ∅ d H right r B)
    (closed : Lift.Closed H) : Vacant d K root (left.lines∪right.lines) := by
  intro p hp
  obtain ⟨z,⟨row,rd,hx,hy⟩,id,eq⟩ := (Finset.mem_union.mp hp).elim
    (Grove.Upward.leafBase lhs) (Grove.Upward.leafBase rhs)
  rw [eq] at hx hy
  rw [id] at rd
  have at_ := pair.extends_ _ _ rd
  refine ⟨⟨Option.map_eq_some_iff.mpr ⟨_,at_,hx⟩,Option.map_eq_some_iff.mpr ⟨_,at_,hy⟩⟩,?_⟩
  intro j head tag
  have addr : FingerTree.Code.read K root 4=some (.ptr leaf) :=
    Option.map_eq_some_iff.mpr ⟨_,pair.parent.data,rfl⟩
  obtain rfl := Word.ptr.inj (Option.some.inj (head.symm.trans addr))
  rw [FingerTree.Code.read,at_,Option.map_some] at tag
  exact pair.fresh_ _ (pair.header (by simp)) (closed _ _ rd 2 _ (Option.some.inj tag))

structure Bearing (hs : Merger.Spec op rel φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (K : Rows 9) (out : Block rel) (root : ℕ) where
  sub : Rows 9
  left : Block rel
  right : Block rel
  i : ℕ
  j : ℕ
  A : List Cell
  B : List Cell
  child : ℕ
  owner : ℕ
  points : out.lines=left.lines∪right.lines
  size : out.weight=left.weight+right.weight
  balanced : left.weight=right.weight
  pair : Mounted sub K d left.lines right.lines A B i j child owner root
  lhs : Family hs ranks ∅ d sub left i A
  rhs : Family hs ranks ∅ d sub right j B
  apart : Disjoint left.lines right.lines
  current : Grove.At d K (left.lines∪right.lines) root pair.fork.upper
  index : Grove.Prepare.Operand.Index.Indexed pair
  owners_ : Owners sub d owner (left.lines∪right.lines)

theorem bearing (tree : Family hs ranks ∅ d K out root Y) (joined : 1<out.weight)
    (old : Vacant d K root out.lines) :
    Nonempty (Bearing hs ranks d K out root) := by
  cases tree with
  | tip _ boundary _ => exact (Nat.ne_of_gt joined boundary.unit).elim
  | @branch sub K l r i j A B child leaf root _ points size balanced pair lhs rhs apart top index =>
    refine ⟨sub,l,r,i,j,A,B,child,leaf,points,size,balanced,pair,lhs,rhs,apart,top,index,?_⟩
    intro p hp
    have live := (Finset.mem_union.mp hp).elim (fun a => lhs.base a) (fun b => rhs.base b)
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp live

    refine ⟨_,rd,?_⟩
    intro h
    exact (old _ (points.symm ▸ hp)).2 leaf
      (Option.map_eq_some_iff.mpr ⟨_,pair.parent.data,rfl⟩)
      (Option.map_eq_some_iff.mpr ⟨_,pair.extends_ _ _ rd,h⟩)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
