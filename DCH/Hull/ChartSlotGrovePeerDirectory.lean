module

public import DCH.Hull.ChartSlotGrovePortalTags
public import DCH.Hull.ChartSlotGroveIndexAddress
import Mathlib.Tactic

/-! Recover the point set of a directory through either of the two source lists. Both source headers point back to this directory. -/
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

def Front (H : Rows 9) (i : ℕ) (p : Point) :=
  ∃k,Wire.word H i 1=some (.ptr k) ∧ PayloadAt H k p

def Directs (H : Rows 9) (dir : ℕ) (p : Point) :=
  ∃a,(Wire.word H dir 3=some (.ptr a) ∨ Wire.word H dir 4=some (.ptr a)) ∧ Front H a p

def Anchored (H : Rows 9) (i : ℕ) (p : Point) :=
  Wire.word H i 0=some .nil ∧
    ((Wire.word H i 2=some .nil ∧ Directs H i p) ∨
    ∃dir,Wire.word H i 2=some (.ptr dir) ∧ Directs H dir p)

def ActiveRow (H : Rows 9) (i : ℕ) (p : Point) :=
  TaggedRow H i p ∧ Wire.word H i 2≠some (.scalar 0) ∨ Anchored H i p

theorem Front.more (front : Front H i p) (ext : Extends H K) : Front K i p := by
  obtain ⟨k,head,cell⟩ := front
  exact ⟨k,Merger.Physical.SourceSplice.Extends.read ext head,cell.more ext⟩

theorem Directs.more (old : Directs H i p) (ext : Extends H K) : Directs K i p := by
  obtain ⟨k,pointer,front⟩ := old
  exact ⟨k,pointer.imp (Merger.Physical.SourceSplice.Extends.read ext)
    (Merger.Physical.SourceSplice.Extends.read ext),front.more ext⟩

theorem Front.mem (front : Front K node p) (ext : Extends H K) (th : Thread H node X) :
    p∈X.map Cell.point := by
  obtain ⟨k,ptr,cell⟩ := front
  have hit := Option.some.inj (ptr.symm.trans (Wire.thread_head (th.extend ext)))
  cases X with
  | nil => cases hit
  | cons x xs =>
    change Word.ptr k=Word.ptr x.addr at hit
    rw [Word.ptr.inj hit] at cell
    exact List.mem_map.mpr ⟨x,List.mem_cons_self,
      ((chain_payload th.cells List.mem_cons_self).more ext).unique cell⟩

theorem Directs.mem (old : Directs K dir p) (ext : Extends H K) (c : Wire.SourcesAt H I dir) :
    p∈I.points := by
  obtain ⟨a,ptr,front⟩ := old
  change p∈I.left.toFinset ∪ I.right.toFinset
  rw [←c.ready.left,←c.ready.right,Finset.mem_union,List.mem_toFinset,List.mem_toFinset]
  rcases ptr with lo|hi
  · rw [Word.ptr.inj (Option.some.inj (lo.symm.trans
      (Merger.Physical.SourceSplice.Extends.read ext c.ready.roots.leftHeader)))] at front
    exact .inl (front.mem ext c.ready.roots.leftSource)
  rw [Word.ptr.inj (Option.some.inj (hi.symm.trans
    (Merger.Physical.SourceSplice.Extends.read ext c.ready.roots.rightHeader)))] at front
  exact .inr (front.mem ext c.ready.roots.rightSource)

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
