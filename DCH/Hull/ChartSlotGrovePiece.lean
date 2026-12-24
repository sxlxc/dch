module

public import DCH.Hull.ChartSlotGroveResolved
import Mathlib.Tactic

/-! Transferred report cells carry stable caller bases and the exact new published handles wherever the non-private frame is intact. -/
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

structure Piece (d : JoinDelete.Physical.Directory) (H : Rows 9) (ls : List Point) (w : Word)
    (X : List Merger.Physical.Cell) (loc : Point → ℕ) : Prop where
  front : w=head X
  chain : Merger.Physical.Chain H 1 X
  order : X.map Merger.Physical.Cell.point=ls
  base : ∀c∈X,c.base=d.base c.point
  ref : ∀c∈X,Wire.word H c.addr 3=some (.ptr (loc c.point))

def Reads (H K : Rows 9) (ids : List ℕ) :=
  ∀i∈ids,∀f,Wire.word K i f=Wire.word H i f

theorem copied_chain (data : Merger.Physical.Chain H 1 X)
    (same : Reads H K (X.map Merger.Physical.Cell.addr))
    (copy : ∀x∈X,∀f : Fin 9,f=0 ∨ f=1 → Wire.word K x.base f=Wire.word H x.base f) :
    Merger.Physical.Chain K 1 X := by
  induction X with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨row,lk,first,next_,point,tail⟩ := data
    have full (f : Fin 9) : Wire.word K c.addr f=some (row f) :=
      (same _ List.mem_cons_self f).trans (Option.map_eq_some_iff.mpr ⟨_,lk,rfl⟩)
    obtain ⟨z,rz,_⟩ := Option.map_eq_some_iff.mp (full 0)
    have eq : z=row := funext fun f => by simpa [Wire.word,FingerTree.Code.read,rz] using full f
    exact ⟨row,eq ▸ rz,first,next_,base_copy point (copy _ List.mem_cons_self),
      ih tail (fun _ hi => same _ (.tail _ hi)) (fun _ hi => copy _ (.tail _ hi))⟩

theorem Piece.move (data : Piece d H ls w X loc)
    (same : Reads H K (X.map Merger.Physical.Cell.addr))
    (copy : ∀x∈X,∀f : Fin 9,f=0 ∨ f=1 → Wire.word K x.base f=Wire.word H x.base f) :
    Piece d K ls w X loc :=
  ⟨data.front,copied_chain data.chain same copy,data.order,data.base,
    fun _ hx => (same _ (List.mem_map_of_mem hx) 3).trans (data.ref _ hx)⟩

theorem copy_level (old : SingletonEdit.Counted H i X) (same : Reads H K (scope i X))
    (copy : ∀x∈X,∀f : Fin 9,f=0 ∨ f=1 → Wire.word K x.base f=Wire.word H x.base f) :
    SingletonEdit.Counted K i X := by
  refine ⟨⟨old.chain.forward.copy (fun _ hi => same _ hi _),
    old.chain.backward.copy (fun _ hi => same _ (by simpa only [scope,List.mem_cons,List.mem_reverse] using hi) _),
    old.chain.unique,copied_chain old.chain.cells (fun _ hi => same _ (.tail _ hi)) copy⟩,
    (same _ List.mem_cons_self _).trans old.count⟩

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
