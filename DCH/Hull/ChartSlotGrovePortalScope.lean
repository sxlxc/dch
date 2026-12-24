module

public import DCH.Hull.ChartSlotGrovePortalLater
public import DCH.Hull.ChartSlotGroveTableKeys
import Mathlib.Tactic

/-! Caller frames preserve the older child heap and new allocations. Compose this property across a physical return, including the packet copy. -/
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

variable {c : Store 16 9}
open Wire (Scanned)
open ReturnLinks (Paired)
variable (done_ : Patched v w s u t X Y loc name A B E F K)
    (res : Resolved v w s u skipped) (scan : Scanned t.heap c.heap (X++Y))

open Operand (Below)
open Operand.Index (Left Right Preserved)
variable {Z : List Merger.Physical.Cell}


open Merger.Physical (Base)

variable {R : ℕ → Prop}

open JoinDelete.Physical.JoinFork (extends_mem)
open Operand.Index (Went From same_cells)

def Future (H D K J : Rows 9) :=
  Agrees (fun i => i∈K.keys ∧ Region H D i) K J

theorem Future.keep (old : Future D H K J) (prior : Extends L H) :
    Future D L K J :=
  old.mono fun _ h => ⟨h.1, fun hi => extends_mem prior (h.2 hi)⟩

theorem Future.continue_ (current : Future D H K J) (next : Future D H J L) : Future D H K L := by
  refine current.trans (next.mono ?_)
  intro i hi
  obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hi.1
  have live : Wire.word J i 0=some (r 0) :=
    (current.same _ hi _).trans (Option.map_eq_some_iff.mpr ⟨_,rd,rfl⟩)
  exact ⟨read_live live,hi.2⟩

theorem turn_future (call : Went v w s c skipped)
    (prior : Extends H D) : Future D v.prior s.heap c.heap := by
  obtain ⟨_,a,_,_,more,step⟩ := call.record
  constructor
  · intro i hi f
    have away : i∉v.pair.issued.ownedRows := fun h =>
      v.pair.fresh_ _ h (hi.2 (extends_mem prior (v.pair.owned_live _ h)))
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hi.1
    have same := (step.repaired.frame i (extends_mem more hi.1) away).trans ((more _ _ rd).trans rd.symm)
    exact congrArg (Option.map (fun u => u f)) same
  intro x ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,step_,_,_,_,fr,_⟩ := step.repaired.records
  obtain ⟨row,lk,x,y⟩ := ok
  exact Merger.Physical.SharedHandle.base_copy (step_.coords ⟨row,more _ _ lk,x,y⟩)
    fun f hf => fr.2.2 _ _ (by omega) (by omega)

def Sibling (v : Layer hs ranks d p H) (D K : Rows 9) :=
  ∀J,Future D v.prior K J →
    Reachable d J (if v.side then v.leftNode else v.rightNode)
      (pair v.leftCells v.rightCells (!v.side))

theorem turn_local (call : Went v w s c skipped) (prior : Extends H D)
    (all_ : D.keys ⊆ s.heap.keys) (keep : From v.prior s.heap v.nodeOf p)
    (selected : LocalPaths d D v.prior s.heap v.nodeOf)
    (sibling : Sibling v D s.heap) :
    LocalPaths d D H c.heap v.root := by
  obtain ⟨Z,b,rows,_,more,step⟩ := call.record
  obtain ⟨t,u,X,Y,loc,name,A,B,E,F,K,ok,patched,change,links,below⟩ := step.record
  intro W th J copy
  rw [←same_cells (change.thread patched.upper.thread) th]
  have future : Future D H c.heap J := copy
  have both := (turn_future call prior).continue_ (future.keep v.pair.extends_)
  have children := Children.combine (selected Z rows _ both) (sibling J both)
  have touch : Agrees (fun i => i∈c.heap.keys ∧ Footprint v b.heap i) c.heap J :=
    copy.mono fun i hi => ⟨hi.1,fun old => v.pair.owned_live i (hi.2 (extends_mem more (all_ old)))⟩
  have live := keep _ v.selected_tree.current.thread Z rows
  have paths := level_later patched ok change touch links live below children
  intro x hx
  rw [←patched.hulls.2.handles x hx]
  exact paths x hx

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
