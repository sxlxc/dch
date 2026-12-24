module

public import DCH.Hull.ChartSlotGrovePortalHandle
import Mathlib.Tactic

/-! A lower handle survives the extractor call. The two calls have disjoint caches and the second call preserves coordinate bases. -/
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

theorem MarkedHandle.through (handle : MarkedHandle t.heap i j pt)
    (heap : b.heap=t.heap) (high : Upper v b u name) (off : i∉v.pair.fork.upperCache.rows) :
    MarkedHandle u.heap i j pt := by
  have live := read_live handle.parent
  have stable : u.heap.lookup i=t.heap.lookup i := by
    rw [high.frame _ (heap.symm ▸ live) off,heap]
  obtain ⟨z,addr,xx,yy⟩ := handle.payload
  obtain ⟨r,rd,x⟩ := Option.map_eq_some_iff.mp xx
  have base : Merger.Physical.Base b.heap ⟨0,z,pt⟩ := by
    rw [heap]
    exact ⟨r,rd,x,by simpa [FingerTree.Code.read,rd] using yy⟩
  obtain ⟨a,at_,x',y'⟩ := high.coords _ base
  refine ⟨?_,?_,z,?_,Option.map_eq_some_iff.mpr ⟨_,at_,x'⟩,Option.map_eq_some_iff.mpr ⟨_,at_,y'⟩⟩
  · rw [FingerTree.Code.read,stable];exact handle.parent
  · rw [FingerTree.Code.read,stable];exact handle.here
  · rw [FingerTree.Code.read,stable];exact addr

def Isolated (v : Layer hs ranks d p H) (X Y : List Merger.Physical.Cell) (i : ℕ) :=
  i∉publicNodes v ∧ i∉(X++Y).map Merger.Physical.Cell.addr

theorem lower_handle (old : Dormant v s.heap w) (low : Lower v s t skipped loc)
    (heap : b.heap=t.heap) (high : Upper v b u name)
    (left : Piece d t.heap report_ (t.reg 0) X loc)
    (right : Piece d u.heap report_ (u.reg 0) Y name)
    (hit : pt∈UpperChain (v.lines.erase p)) :
    MarkedHandle u.heap (loc pt) v.pair.fork.childDir pt ∧
      (loc pt∈s.heap.keys → loc pt∈sleeping v) ∧ Isolated v X Y (loc pt) := by
  have visible : pt∈(v.before.replace v.side p input_).visible := by
    rw [v.lower.2.1,Layer.after,JoinDelete.inputsAt_visible,←Finset.erase_union_distrib]
    exact hit
  obtain ⟨handle,away,prior⟩ := low.handle old.lower_ready visible left.front left.chain
  have off : loc pt∉v.pair.fork.upperCache.rows := by
    intro hi
    have live := pending_live old (v.pair.private_ (List.mem_append_right _ hi))
    exact v.pair.fork.cacheSeparate (prior live) hi
  refine ⟨handle.through heap high off,fun live => List.mem_append_left _ (prior live),
    fun hi => (shield_prior old hi).2
    (List.mem_append_left _ (prior (shield_prior old hi).1)),?_⟩
  rw [List.map_append]
  intro both
  have hy := (List.mem_append.mp both).resolve_left away
  have live : loc pt∈b.heap.keys := by rw [heap];exact read_live handle.parent
  exact (high.owned Y right.front right.chain _ hy).elim (fun h => h live) off

end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
