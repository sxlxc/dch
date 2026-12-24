module

public import DCH.JoinDelete.ExtractorRouteRetain
import Mathlib.Tactic

/-! The old pivot slots remain readable until the two report walks have recovered their node pointers. -/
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

variable {dst : Entry}
local notation "start_" => (v.extend (held j (t.reg 0)))
local notation "restored_" => Restored D client_ (x'.movedTo v.heap) y' slots
  mid_ news_ (t.reg 0) (v.reg 0) A B F l r start_ dst
local notation "passed_" => Passed first_ other_ (x'.movedTo v.heap) y' A B

structure Pin (h : Storage) (x : Site) (p : Point) (node i : ℕ) : Prop where
  slot : x.Slot p i
  owner : FingerTree.Code.read x.heap i 2=some (.ptr node)
  away : i∉h.keys

structure Pinned (h : Storage) (x y : Site) (slots : Point → List ℕ)
    (l r : ℕ) (p : Point) (i j : ℕ) : Prop where
  lower : Pin h x p l i
  upper : Pin h y p r j
  path : ∃rest,slots p=j::i::rest

theorem Pinned.selected (pin : Pinned h x y slots l r p i j) (ix : Indexed D x y slots p) :
    Selected h x y p i j := by
  obtain ⟨rest,eq⟩ := pin.path
  have off := ix.free j (by simp [eq])
  exact ⟨pin.lower.slot,pin.upper.slot,off.2.1,pin.lower.away,pin.upper.away⟩

theorem Pinned.down (pin : Pinned h x y slots l r p i j) (ix : Indexed D x y slots p) :
    FingerTree.Code.read x.heap (D.base p) 5=some (.ptr j) ∧
    FingerTree.Code.read x.heap j 5=some (.ptr i) := by
  obtain ⟨rest,eq⟩ := pin.path
  have stack := ix.stack
  rw [eq] at stack
  exact ⟨stack.down.1,stack.down.2.1⟩

theorem Removed.nodes (run : removed_) (pin : Pinned h x y slots l r pivot.point i j)
    (ix : Indexed D first_ other_ slots pivot.point) (fr : passed_) :
    FingerTree.Code.read v.heap j 5=some (.ptr i) ∧
    FingerTree.Code.read v.heap i 2=some (.ptr l) ∧
    FingerTree.Code.read v.heap j 2=some (.ptr r) := by
  obtain ⟨rest,eq⟩ := pin.path
  have a := fr.still (ix.free i (by simp [eq]))
  have b := fr.still (ix.free j (by simp [eq]))
  have stk := ix.stack
  rw [eq] at stk
  refine ⟨(b 5).trans stk.down.2.1,(a 2).trans ?_,(b 2).trans ?_⟩
  · change FingerTree.Code.read w.heap i 2=_
    unfold FingerTree.Code.read
    rw [run.preserve.rows _ pin.lower.away];exact pin.lower.owner
  · change FingerTree.Code.read w.heap j 2=_
    unfold FingerTree.Code.read
    rw [run.preserve.rows _ pin.upper.away,run.descent.open_.pair.same];exact pin.upper.owner

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
