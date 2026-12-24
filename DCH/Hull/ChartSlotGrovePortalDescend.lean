module

public import DCH.Hull.ChartSlotGrovePortalScanned
public import DCH.Hull.ChartSlotGroveIndexTerminal
import Mathlib.Tactic

/-! Recover the two kinds of downward link. Old links keep the same target and new links use the correspondence recorded by the physical scan. -/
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

theorem missed (hull : JoinDelete.Physical.JoinVisibility.HullList d J (S.erase p) X)
    (hx : x∈X) : x.point≠p := by
  have mem : x.point∈UpperChain (S.erase p) := by rw [←hull.points];exact List.mem_map_of_mem hx
  exact (Finset.mem_erase.mp (upperVertices_subset _ (mem_upperChain.mp mem))).1

include done_ res scan in
theorem descend_first (active : ∀x∈pair v.leftCells v.rightCells v.side,x.point≠p → x∈Z)
    (below : Below c.heap (Left v Z) (Right v Z) X) :
    Below c.heap (Left v Z) (Right v Z) (A++X++B) := by
  intro x hx
  rcases old_or_report done_.input.bottom hx with live|fresh
  · obtain ⟨side,_,y,hy,pt,ptr⟩ := (v.pair.low _ live).1
    have h := List.mem_map_of_mem (f:=Merger.Physical.Cell.addr) live
    refine ⟨side,y,?_,pt,(public_field done_ res scan (List.mem_append_left _ (.tail _ h))
      (by rw [List.map_append];exact List.mem_append_left _ h) (.inr rfl)).trans ptr⟩
    by_cases which : side=v.side
    · subst side
      have keep := active _ hy (fun eq => missed done_.hulls.1 hx (pt.symm.trans eq))
      cases h : v.side <;> simpa [pair,Left,Right,h] using keep
    cases side <;> cases h : v.side <;> simp [h] at which <;> simp [pair,Left,Right,h] <;> exact hy
  exact below _ fresh

include done_ res scan in
theorem descend_second (links : Paired c.heap X Y v.child v.root) (hx : x∈E++Y++F) :
    ∃y∈A++X++B,y.point=x.point ∧ Wire.word c.heap x.addr 5=some (.ptr y.addr) := by
  rcases old_or_report done_.input.top hx with live|fresh
  · obtain ⟨side,_,y,hy,pt,ptr⟩ := (v.pair.high _ live).1
    have h := List.mem_map_of_mem (f:=Merger.Physical.Cell.addr) live
    refine ⟨y,?_,pt,(public_field done_ res scan (List.mem_append_right _ (.tail _ h))
      (by rw [List.map_append];exact List.mem_append_right _ h) (.inr rfl)).trans ptr⟩
    cases side
    · have chain := done_.both.1.chain
      exact Operand.Index.preserved chain done_.input.bottom v.py _ chain _ hy
        (fun eq => missed done_.hulls.2 hx (pt.symm.trans eq))
    · cases hy
  obtain ⟨y,hy,eq,_,_,ptr⟩ := links.upper fresh
  exact ⟨y,List.mem_append_left _ (List.mem_append_right _ hy),eq,ptr⟩

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
