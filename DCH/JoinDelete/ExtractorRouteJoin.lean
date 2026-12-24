module

public import DCH.JoinDelete.ExtractorRouteBirth
import Mathlib.Tactic

/-! The two successful creations give a shared pair. Fresh slots protect the saved occurrence in each direction. -/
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

variable {S R U : Finset Point} {m n : Mem} {node N : ℕ} {cells : List Cell}
  {ans : CallResult Cache}
open Merger.Physical.BridgeCode (exclusive)

variable {m' n' : Mem} {node' l' r' N' : ℕ} {cells' : List Cell} {ans' : CallResult Cache}
local notation "child_" => Born D m n node l r S R N cells x ans
local notation "parent_" => Born D m' n' node' l' r' (S∪R) U N' cells' y ans'

theorem Slot.extend (slot : x.Slot p i) (ext : Extends x.heap h) :
    (x.movedTo h).Slot p i := ⟨slot.external,SourceSplice.Extends.read ext slot.field⟩

theorem extend_heap (state : Valid D x) (ext : Extends x.heap h) :
    Valid D (x.movedTo h) := by
  refine moved state h ?_ ?_ ?_
  · intro j bad
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp
      (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp (private_live state bad)))
    exact (ext _ _ lk).trans lk.symm
  · obtain ⟨reg,es,pre,_⟩ := state.physical.resident.1.expose
    intro c hc
    exact ((List.mem_append.mp hc).elim (Chain.hasPayload (pre.roots.leftSource.extend ext).cells)
      (Chain.hasPayload (pre.roots.rightSource.extend ext).cells)).2
  · intro p hit
    obtain ⟨i,slot⟩ := state.physical.slots p hit
    exact ⟨i,Slot.extend (x:=x) slot ext⟩

theorem Born.pair (child : child_) (parent_1 : parent_)
    (same : x.heap=m'.heap) (third : ∀q∈UpperChain U,D.base q∈m.heap.keys) :
    Pair D (x.movedTo n'.heap) y := by
  have ext : Extends x.heap n'.heap := by rw [same];exact parent_1.before
  have spare (j) (live : j∈x.heap.keys) : y.free j :=
    parent_1.shared.physical.private_ j (by rw [←same];exact live)
  have source (q) (mem : q∈y.input.points) : D.base q∈m.heap.keys := by
    rw [parent_1.input] at mem
    rcases Finset.mem_union.mp mem with first|second
    · have hit : q∈x.input.visible := by
        rw [child.input,inputsAt_visible]
        exact List.mem_toFinset.mp first
      exact child.bases _ (upperVertices_subset _ (mem_upperChain.mp hit))
    · exact third _ (List.mem_toFinset.mp second)
  refine ⟨extend_heap child.shared.widen ext,parent_1.shared.widen,parent_1.heap.symm,?_,?_,?_,?_,?_⟩
  · intro j
    by_cases hit : j∈x.heap.keys
    · exact .inr (spare j hit)
    · exact .inl (child.shared.outside_free hit)
  · intro q hit eq
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp
      (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp (child.bases q hit)))
    exact (spare _ (Finmap.mem_of_lookup_eq_some (child.shared.physical.ext _ _ lk))).header
      (List.mem_cons.mpr (.inl eq))
  · intro q hit eq
    exact (child.shared.physical.private_ _ (source q hit)).header (List.mem_cons.mpr (.inl eq))
  · intro q hit
    obtain ⟨j,slot⟩ := child.shared.physical.slots q hit
    exact ⟨j,Slot.extend (x:=x) slot ext,spare _ (SharedHandle.Retained.read_live slot.field)⟩
  · intro q hit
    obtain ⟨j,slot,off⟩ := parent_1.fresh q hit
    exact ⟨j,slot,child.shared.outside_free (by change j∉x.heap.keys;rw [same];exact off)⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
