module

public import DCH.JoinDelete.ExtractorRouteDelete
import Mathlib.Tactic

/-! External records in an active pair survive either merger update. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Routed
open ForkPath.Borrowed.Compact
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
open Books (ResidentState)
open History
open Zig

local notation "cap_" => bound Books.rate
variable {s : Cache} {g : Point → ℕ} {π : Equiv.Perm ℕ}
  {a : CallResult ResidentState}

open ExtractorMove (Local)
variable {D : Physical.Directory} {h : Storage} {dir l r i : ℕ}
  {u t : Local} {w z : History.State} {b : Port.Store}
  {book : LocatorTable} {e : Request} {fields : Port.Table a.state}

variable {k : Storage} {x : Cell} {xs A B : List Cell} {es : List Item}
open ExtractorInstall (cacheRows ready_copy)
open ForkPath.Borrowed

namespace Site
variable {x y : Site}

variable {ans out : CallResult Cache} {x' y' : Site} {j : ℕ} {v : Local}
local notation "call_" => Step D x e u t i x' ans

def Held (h : Storage) (x : Site) := h.keys⊆x.heap.keys

/-- Exact change on the external rows, including the physical slot
and base records. The projected heap is not traversed. -/
structure Stable (x x' : Site) : Prop where
  kept : ∀j∈x.heap.keys,x.free j → x'.heap.lookup j=x.heap.lookup j ∧ x'.free j

theorem Step.stable (call : call_) : Stable x x' := by
  obtain ⟨_,_,_,act,rfl⟩ := call
  constructor
  intro j hit off
  obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hit))
  exact ⟨((frame_step act).1 _ _ ((caller_lookup off).trans lk)).trans lk.symm,
    (frame_step act).2 _ (caller_keys.mpr ⟨hit,off⟩)⟩

theorem Stable.live (fr : Stable x x') (hit : j∈x.heap.keys) (off : x.free j) :
    j∈x'.heap.keys := by
  obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp hit))
  exact Finmap.mem_of_lookup_eq_some ((fr.kept j hit off).1.trans lk)

theorem Stable.read (fr : Stable x x') (off : x.free j)
    {f : Fin 9} {b : Word} (rd : FingerTree.Code.read x.heap j f=some b) :
    FingerTree.Code.read x'.heap j f=some b := by
  unfold FingerTree.Code.read
  rw [(fr.kept _ (SharedHandle.Retained.read_live rd) off).1]
  exact rd

theorem Stable.other (fr : Stable x x') (same : x.heap=y.heap)
    (slot : y.Slot p j) (off : x.free j) : (y.movedTo x'.heap).Slot p j ∧ x'.free j := by
  have old : FingerTree.Code.read x.heap j 3=some (.ptr (y.handle p)) := by
    rw [same];exact slot.field
  exact ⟨⟨slot.external,fr.read off old⟩,(fr.kept _ (SharedHandle.Retained.read_live old) off).2⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
