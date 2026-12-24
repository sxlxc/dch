module

public import DCH.JoinDelete.ExtractorRouteAccount
import Mathlib.Tactic

/-! Release one leaf cell and recover the remaining protected rows and occurrence stacks. -/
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

/-- The client domain after the splice omits the released leaf cell. -/
def restricted (h k : Storage) : Storage :=
  Finmap.keysLookupEquiv.symm
    ⟨⟨h.keys∩k.keys,fun i => if i∈h.keys then k.lookup i else none⟩,
      fun i => by by_cases hit : i∈h.keys <;>
        simp [hit,Finmap.lookup_isSome,Finmap.mem_keys]⟩

theorem restricted_keys : i∈(restricted h k).keys ↔ i∈h.keys ∧ i∈k.keys := by
  simp [restricted]

def Clear (F : Finset Point) (slots : Point → List ℕ) (node : ℕ) (xs : List Cell) :=
  ∀p∈F,∀i∈slots p,i∉node::xs.map Cell.addr

open Paper.Refresh

open Merger.Physical.BridgeCode (Script assign)
variable {j l₀ : ℕ} {pre post : List Cell} {pivot : Cell}
  {live : Point → Bool} {time units_ : ℕ}
local notation "leaf_" => pre++pivot::post
local notation "without_" => pre++post

variable {R U : Finset Point} {sd : Bool}
local notation "oldSet_" => (leafPoints (leaf_))
local notation "newSet_" => (leafPoints (without_))
local notation "erase_" => (eraseAt sd pivot.point)
local notation "down_" => Descent D h x y u l₀ pre pivot post R U sd d

variable {w v : Local} {ans out : CallResult Cache} {x' y' : Site}
local notation "first_" => (x.movedTo w.heap)
local notation "other_" => (y.movedTo w.heap)

local notation "removed_" => Removed D h x y u l₀ pre pivot post R U sd d i j w t v x' y' ans out

open LocatorStack (Stack BatchFrame After)
variable {slots : Point → List ℕ} {F : Finset Point}
local notation "client_" => (restricted h w.heap)
local notation "mid_" => newlyVisible (oldSet_∪R) (newSet_∪R)
local notation "news_" => newlyVisible (oldSet_∪R∪U) (newSet_∪R∪U)

theorem Removed.retain (run : removed_) :
    OpenPair D client_ first_ other_ ∧ Held client_ first_ ∧
      ∀i∈l₀::(without_).map Cell.addr,i∈(client_).keys := by
  have pair := run.descent.open_.after run.preserve
  refine ⟨pair.narrow (fun _ hj => (restricted_keys.mp hj).1),
    fun _ hj => (restricted_keys.mp hj).2,?_⟩
  intro a ha
  apply restricted_keys.mpr
  rcases List.mem_cons.mp ha with rfl|mem
  · exact ⟨run.descent.inside _ List.mem_cons_self,SharedHandle.Retained.read_live run.leaf.count⟩
  refine ⟨run.descent.inside _ (.tail _ ?_),run.leaf.thread.cells.live _ mem⟩
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
  exact List.mem_map_of_mem (List.mem_append.mpr ((List.mem_append.mp hq).imp_right (List.mem_cons_of_mem _)))

theorem Removed.reindex (run : removed_) (old : Index D x y slots F)
    (clear : Clear F slots l₀ (leaf_)) : Index D first_ other_ slots F := by
  intro q hq
  have before := old q hq
  have fixed (a) (ha : a∈D.base q::slots q) : w.heap.lookup a=x.heap.lookup a := by
    rcases List.mem_cons.mp ha with rfl|mem
    · exact run.preserve.coords _ before.base
    rw [run.rows _ (clear _ hq _ mem),run.descent.entry]
  refine ⟨?_,before.stack.transport (fun a ha f => ?_),?_⟩
  · obtain ⟨row,lk,px,py⟩ := before.base
    exact ⟨row,(fixed _ List.mem_cons_self).trans lk,px,py⟩
  · change FingerTree.Code.read w.heap a f=_
    unfold FingerTree.Code.read;rw [fixed a ha]
  · intro a ha
    obtain ⟨row,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr
      (Finmap.mem_keys.mp (before.free a ha).1))
    exact ⟨Finmap.mem_of_lookup_eq_some ((fixed _ ha).trans lk),(before.free a ha).2⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
