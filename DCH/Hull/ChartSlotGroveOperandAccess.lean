module

public import DCH.Hull.ChartSlotGroveLinked
import Mathlib.Tactic

/-! Live lower handles identify the exact source side of every reported occurrence, even when the report mixes both operands. -/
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
abbrev Vertex := Merger.Physical.Cell

local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)

structure Access (v : Layer hs ranks d p H) (s : Store 16 9) (A B : List Vertex) : Prop where
  lhs : Thread s.heap v.leftNode A
  rhs : Thread s.heap v.rightNode B
  left : JoinVisibility.HullList d s.heap (v.leftBlock.lines.erase p) A
  right : JoinVisibility.HullList d s.heap (v.rightBlock.lines.erase p) B
  separate : (scope v.leftNode A++scope v.rightNode B).Disjoint v.pair.fork.lowerCache.rows

theorem Access.call (current : Access v s A B) (low : Lower v s t skipped loc) :
    Access v t A B := by
  have pass {i} {X : List Vertex} (th : Thread s.heap i X)
      (incl : ∀j∈scope i X,j∈scope v.leftNode A++scope v.rightNode B) :
      Thread t.heap i X := by
    have copy {j} (hit : j∈scope i X) (f : Fin 9) :
        Wire.word t.heap j f=Wire.word s.heap j f := by
      rw [Wire.word,FingerTree.Code.read,low.frame _ (SingletonEdit.Upper.member th hit)
        (current.separate (incl _ hit))]
      rfl
    have front := th.forward.copy (k:=t.heap) (fun _ hi => copy hi _)
    refine ⟨front,th.backward.copy (fun _ hi => copy (by simpa [scope] using hi) _),
      th.unique,build_chain _ front.2 ?_⟩
    intro x hx
    have pair := Merger.Physical.SourceSplice.Chain.hasPayload th.cells hx
    exact ⟨(copy (.tail _ (List.mem_map_of_mem hx)) _).trans pair.1,low.coords _ pair.2⟩
  have a := pass current.lhs (fun _ hi => List.mem_append_left _ hi)
  have b := pass current.rhs (fun _ hi => List.mem_append_right _ hi)
  exact ⟨a,b,⟨a.cells,current.left.points,current.left.handles⟩,
    ⟨b.cells,current.right.points,current.right.handles⟩,current.separate⟩

theorem exposed {x : Vertex} (part : Piece d t.heap report_ (t.reg 0) X loc)
    (hx : x∈X) : x.point∈v.after.visible := by
  have seen : x.point∈report_ := part.order ▸ List.mem_map_of_mem hx
  rw [←v.lower.2.2.2.2] at seen
  exact (List.mem_filter.mp seen).1

theorem sides (v : Layer hs ranks d p H) : Disjoint (v.leftBlock.lines.erase p) (v.rightBlock.lines.erase p) :=
  v.apart.mono (Finset.erase_subset ..) (Finset.erase_subset ..)

theorem positions {i j k : ℕ} {P Q : List Vertex}
    (data : Compact.Stored d i j k P Q v.after loc t.heap)
    (current : Access v t A B)
    (part : Piece d t.heap report_ (t.reg 0) X loc) :
    Wire.Aligned t.heap (pair A B) X := by
  obtain ⟨reg,es,ready,names⟩ := data.1.expose
  intro x hx
  have vis := exposed part hx
  have present := upperVertices_subset _ (mem_upperChain.mp vis)
  have same := names x.point (JoinDelete.Physical.ForkPath.Borrowed.Compact.points_of_ready ready present)
  change x.point∈(UpperChain left_).toFinset∪(UpperChain right_).toFinset at present
  rcases Finset.mem_union.mp present with l|r
  · have hit := List.mem_toFinset.mp l
    obtain ⟨tag,slot,which⟩ := ForkPath.direction (side:=false) ready (sides v) hit
    rw [same] at slot
    rw [←current.left.points] at hit
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hit
    exact ⟨false,⟨_,tag,part.ref _ hx,slot,which⟩,
      y,hy,eq,(current.left.handles _ hy).trans ((congrArg d.base eq).trans (part.base _ hx).symm)⟩
  · have hit := List.mem_toFinset.mp r
    obtain ⟨tag,slot,which⟩ := ForkPath.direction (side:=true) ready (sides v).symm hit
    rw [same] at slot
    rw [←current.right.points] at hit
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hit
    exact ⟨true,⟨_,tag,part.ref _ hx,slot,which⟩,
      y,hy,eq,(current.right.handles _ hy).trans ((congrArg d.base eq).trans (part.base _ hx).symm)⟩

end Operand
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
