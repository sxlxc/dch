module

public import DCH.Hull.ChartSlotGrovePortalPaths
public import DCH.Hull.ChartSlotGroveIndexLoop
public import DCH.Hull.ChartSlotGroveIndexLayout
import Mathlib.Tactic

/-! Connect both repaired levels to the child roots that the indexed loop actually supplied. -/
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


open Operand.Index (same_cells From Went)

def LinkedAt (H : Rows 9) (node : ℕ) :=
  ∀X,Thread H node X → Paths H node X

theorem linked_of_paths (th : Thread H node X) (paths : Paths H node X) : LinkedAt H node :=
  fun _ h => (same_cells th h) ▸ paths

theorem root_linked (old : Nonempty (Root d H S (.ptr node))) : LinkedAt H node := by
  obtain ⟨r⟩ := old
  have eq := Word.ptr.inj r.handle
  rw [eq]
  exact linked_of_paths r.thread r.vertical

theorem turn_linked (call : Went v w s c skipped)
    (keep : From v.prior s.heap v.nodeOf p)
    (children : ∀Z,Thread s.heap v.nodeOf Z → Children v c.heap Z) : LinkedAt c.heap v.root := by
  obtain ⟨Z,b,rows,_,_,step⟩ := call.record
  obtain ⟨t,u,X,Y,loc,name,A,B,E,F,K,ok,patched,change,links,below⟩ := step.record
  have live := keep _ v.selected_tree.current.thread Z rows
  exact linked_of_paths (change.thread patched.upper.thread)
    (level_paths patched ok change links live below (children _ rows))

theorem Children.combine
    (selected : Reachable d K v.nodeOf Z)
    (other : Reachable d K (if v.side then v.leftNode else v.rightNode)
      (pair v.leftCells v.rightCells (!v.side))) :
    Children v K Z := by
  intro r
  unfold Layer.nodeOf at selected
  cases r <;> cases h : v.side <;> simp only [Left,Right,pair,h,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_false,ite_true] at * <;> assumption

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
