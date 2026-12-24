module

public import DCH.Hull.ChartSlotGrovePeerMounted
public import DCH.Hull.ChartSlotGrovePortalReturn
public import DCH.Hull.ChartSlotGroveIndexReassemble
import Mathlib.Tactic

/-! Carry row equality to a sibling's restricted heap. Only a scalar point base may lose its deletion flag. -/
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

structure Sound (H J : Rows 9) (S : Finset Point) : Prop extends OutsideTree H J S where
  stay : ∀i∈H.keys,(∀q∈S,¬ActiveRow H i q) →
    ∀f,f≠6 ∨ Operand.Index.Address H i → Wire.word J i f=Wire.word H i f

theorem protected_row (old : Extends H K) (live : i∈H.keys) (out : Sound K J S)
    (off : ∀q∈S,¬ActiveRow K i q) (f : Fin 9) (use : f≠6 ∨ Operand.Index.Address H i) :
    Wire.word (slice K H J) i f=Wire.word H i f := by
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp live
  have same : K.lookup i=H.lookup i := (old _ _ rd).trans rd.symm
  have valid := extends_mem old live
  have keep : i∈(slice K H J).keys :=
    slice_keys.mpr ⟨out.keys valid,.inl (fun _ => live)⟩
  have guard : f≠6 ∨ Operand.Index.Address K i := by
    simp only [Operand.Index.Address,Wire.word,FingerTree.Code.read,same]
    exact use
  have eq := out.stay _ valid off _ guard
  rw [Wire.word,FingerTree.Code.read,slice_inside keep]
  exact eq.trans (congrArg (Option.map (fun u : Fin 9 → Word => u f)) same)

theorem Sound.point_at (out : Sound K J S) (old : Extends H K) (base : Base H x) :
    Base (slice K H J) x := by
  obtain ⟨r,rd,a,b⟩ := base
  exact slice_coords _ _ (out.point x ⟨_,old _ _ rd,a,b⟩)

theorem Sound.clear_at (out : Sound K J S) (old : Extends H K) (sep : Disjoint T S) :
    Clear H (slice K H J) T := by
  refine ⟨?_,fun _ h => out.point_at old h⟩
  intro q hq i hi f ne
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hi.live
  have same : K.lookup i=H.lookup i := (old _ _ rd).trans rd.symm
  have keep : i∈(slice K H J).keys :=
    slice_keys.mpr ⟨out.keys (extends_mem old hi.live),.inl (fun _ => hi.live)⟩
  rw [Wire.word,FingerTree.Code.read,slice_inside keep]
  exact (out.spare q (Finset.disjoint_left.mp sep hq) _ (hi.more old) f ne).trans
    (congrArg (Option.map (fun u : Fin 9 → Word => u f)) same)

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
