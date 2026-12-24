module

public import DCH.Hull.ChartSlotGroveIndexTurnScratch
import Mathlib.Tactic

/-! The updated endpoint links and the retained metadata determine every field of a level header. -/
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

open Merger.Physical.SourceSplice (reverseLast)
open Merger.Physical.SharedHandle.Creation (lookup_of_fields)

variable {lo up : Point → ℕ} {pre post lhs rhs : List Vertex}
  (res : Resolved v w s u skipped) (put : Patched v w s u t X Y lo up pre post lhs rhs K)
  (scan : Scanned t.heap c.heap (X++Y))

include res put scan

theorem keep_level (old : JoinLevel.Root s.heap node dir ll rr A)
    (current : SingletonEdit.Counted t.heap node B)
    (pub : node∈publicNodes v) (own : node∈[v.root,v.child,v.leaf])
    (scratch : Wire.word c.heap node 7=Wire.word H node 7) :
    JoinLevel.Root c.heap node dir ll rr B := by
  have off := put.input.returned.fresh _ (shield_prior res.old pub)
  have free : c.heap.lookup node=t.heap.lookup node := scan.2.1 _ (by rw [List.map_append];exact off)
  have was (f) : Wire.word s.heap node f=some (JoinLevel.header dir ll rr A f) :=
    Option.map_eq_some_iff.mpr ⟨_,old.data,rfl⟩
  have copy (f : Fin 9) (hf : f≠1 ∧ f≠2 ∧ f≠7 ∧ f≠8) :
      Wire.word c.heap node f=some (JoinLevel.header dir ll rr A f) := by
    have avoid := not_or.mp (by rw [←List.mem_append];exact off :
      ¬(node∈X.map Merger.Physical.Cell.addr ∨ node∈Y.map Merger.Physical.Cell.addr))
    rw [Wire.word,FingerTree.Code.read,free]
    exact (put.upper.same _ _ hf.1 hf.2.2.2 hf.2.2.1 (.inr hf.2.1) (.inl avoid.2)).trans
      ((put.lower.same _ _ hf.1 hf.2.2.2 hf.2.2.1 (.inr hf.2.1) (.inl avoid.1)).trans
        ((active_rows res _ pub f).trans (was _)))
  have reserved := scratch.trans ((res.old.records node (v.pair.header own) 7
    (.inl (by decide))).symm.trans (was 7))
  have root := scan.thread current.chain
  refine ⟨lookup_of_fields ?_,root⟩
  intro f
  fin_cases f
  · exact copy 0 (by decide)
  · change FingerTree.Code.read c.heap node 1=some (head B)
    rw [←show nextAt (B.map Merger.Physical.Cell.addr) .nil=head B by cases B <;> rfl]
    exact root.forward.1
  · rw [FingerTree.Code.read,free]
    exact current.count
  · exact copy 3 (by decide)
  · exact copy 4 (by decide)
  · exact copy 5 (by decide)
  · exact copy 6 (by decide)
  · exact reserved
  · change FingerTree.Code.read c.heap node 8=some (Merger.Physical.SourceSplice.ptr
      (Merger.Physical.SourceSplice.lastAddr B))
    rw [←reverseLast]
    exact root.backward.1

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
