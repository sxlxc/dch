module

public import DCH.Hull.ChartSlotGrovePortalKeep
import Mathlib.Tactic

/-! Rebuild both levels in any later heap that leaves the pair intact. No rescan of the inputs or reports is charged. -/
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

variable (copy : Agrees (fun i => i∈c.heap.keys ∧ Footprint v s.heap i) c.heap J)

include done_ res scan copy in
theorem level_later (links : Paired c.heap X Y v.child v.root)
    (active : ∀x∈pair v.leftCells v.rightCells v.side,x.point≠p → x∈Z)
    (below : Below c.heap (Left v Z) (Right v Z) X) (kids : Children v J Z) :
    Paths J v.root (E++Y++F) := by
  obtain ⟨first,second⟩ := done_.supported res
  obtain ⟨low_,high_⟩ := levels done_ res scan links
  have low := copy.localLevel low_ (slots done_).1
  have high := copy.localLevel high_ (slots done_).2
  have bot : Reachable d J v.child (A++X++B) := by
    intro x hx
    obtain ⟨r,z,hz,pt,edge⟩ := descend_first done_ res scan active below _ hx
    obtain ⟨n,path⟩ := kids r z hz
    rw [pt] at path
    obtain ⟨here,top⟩ := low.2 _ hx
    rw [done_.hulls.1.handles _ hx] at here
    refine ⟨n+1,.push here top (copy.field ((slots done_).1 _ (.tail _ (List.mem_map_of_mem hx))) edge)
      (portal_later done_ res scan copy (first _ hx) ((slots done_).1 _ (.tail _ (List.mem_map_of_mem hx)))
      (List.mem_append_left _ List.mem_cons_self)
      (Option.map_eq_some_iff.mpr ⟨_,res.old.lowerLevel.data,rfl⟩) r ?_) path⟩
    cases r <;> exact Option.map_eq_some_iff.mpr ⟨_,res.old.lowerLevel.data,rfl⟩
  intro x hx
  obtain ⟨z,hz,pt,edge⟩ := descend_second done_ res scan links hx
  obtain ⟨n,path⟩ := bot _ hz
  rw [pt,←done_.hulls.2.handles _ hx] at path
  obtain ⟨here,top⟩ := high.2 _ hx
  exact ⟨n+1,.push here top (copy.field ((slots done_).2 _ (.tail _ (List.mem_map_of_mem hx))) edge)
      (portal_later done_ res scan copy (second _ hx) ((slots done_).2 _ (.tail _ (List.mem_map_of_mem hx)))
    (List.mem_append_right _ List.mem_cons_self)
    (Option.map_eq_some_iff.mpr ⟨_,res.old.parent.data,rfl⟩) false
    (Option.map_eq_some_iff.mpr ⟨_,res.old.parent.data,rfl⟩)) path⟩


end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
