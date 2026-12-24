module

public import DCH.Hull.ChartSlotGroveIndexPublished
public import DCH.Hull.ChartSlotGrovePortalPatch
import Mathlib.Tactic

/-! Identify the exact current locators for old and newly reported vertices on both levels. -/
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

variable {lo up : Point → ℕ} {pre post lhs rhs : List Vertex}
  (res : Resolved v w s u skipped) (put : Patched v w s u t X Y lo up pre post lhs rhs K)
  (scan : Scanned t.heap c.heap (X++Y))

include res put scan

theorem slot_handles (low : Lower v s a skipped loc) (heap : b.heap=a.heap)
    (high : Upper v b u name) (carry : Carry v w (a.reg 0) u) :
    (∀x∈pre++X++post,Wire.word c.heap x.addr 3=some (.ptr (loc x.point))) ∧
    (∀x∈lhs++Y++rhs,Wire.word c.heap x.addr 3=some (.ptr (name x.point))) := by
  obtain ⟨left,right⟩ := recovered res.old low heap high carry put.input.returned
  constructor
  · intro x hx
    refine (metadata put scan (.inr (.inl rfl))).trans ?_
    rcases old_or_report put.input.bottom hx with live|new_
    · have mem : x.point∈v.before.visible := by
        rw [Layer.before,JoinDelete.inputsAt_visible,←v.pair.fork.lowerHull.points]
        exact List.mem_map_of_mem live
      obtain ⟨_,_,out⟩ := low.outcome
      rw [out.stable _ (upperVertices_subset _ (mem_upperChain.mp mem))]
      exact (active_rows res _ (List.mem_append_left _ (.tail _ (List.mem_map_of_mem live))) 3).trans
        (lower_fields res.old _ live)
    exact (lower_through res.old low heap high left).ref x new_
  · intro x hx
    refine (metadata put scan (.inr (.inl rfl))).trans ?_
    rcases old_or_report put.input.top hx with live|new_
    · have mem : x.point∈(side v.lines).visible := by
        rw [SingletonEdit.Upper.visible,Layer.lines,←v.pair.fork.upperHull.points]
        exact List.mem_map_of_mem live
      obtain ⟨_,_,out⟩ := high.outcome
      rw [out.stable _ (upperVertices_subset _ (mem_upperChain.mp mem))]
      exact (active_rows res _ (List.mem_append_right _ (.tail _ (List.mem_map_of_mem live))) 3).trans
        (upper_fields res.old _ live)
    exact right.ref x new_

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
