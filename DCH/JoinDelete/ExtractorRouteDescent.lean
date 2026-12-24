module

public import DCH.JoinDelete.ExtractorRouteLeaf
import Mathlib.Tactic

/-! From an exposed leaf occurrence, identify the two published slots. No intermediate chain or edit legality is assumed. -/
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

def leafPoints (xs : List Cell) := (xs.map Cell.point).toFinset
def eraseAt (side : Bool) (p : Point) : Request := ⟨side,p,[],.nil⟩

structure Descent (D : Physical.Directory) (h : Storage) (x y : Site)
    (u : Local) (l₀ : ℕ) (pre : List Cell) (pivot : Cell) (post : List Cell)
    (R U : Finset Point) (sd d : Bool) : Prop where
  open_ : OpenPair D h x y
  entry : u.heap=x.heap
  leaf : Promote.Leaf D u.heap l₀ (pre++pivot::post)
  inside : ∀j∈l₀::(pre++pivot::post).map Cell.addr,j∈h.keys
  base : u.reg 0=.ptr pivot.base
  root : u.reg 1=.ptr l₀
  lower : x.input=inputsAt sd (leafPoints (pre++pivot::post)) R
  upper : y.input=inputsAt d (leafPoints (pre++pivot::post)∪R) U
  dis : Disjoint (leafPoints (pre++pivot::post)) R
  sep : Disjoint (leafPoints (pre++pivot::post)∪R) U
  exposed : pivot.point∈UpperChain (leafPoints (pre++pivot::post)∪R∪U)

structure Selected (h : Storage) (x y : Site) (p : Point) (i j : ℕ) : Prop where
  first : x.Slot p i
  second : y.Slot p j
  held : x.free j
  off : i∉h.keys
  away : j∉h.keys

variable {R U : Finset Point} {sd : Bool}
local notation "oldSet_" => (leafPoints (leaf_))
local notation "newSet_" => (leafPoints (without_))
local notation "erase_" => (eraseAt sd pivot.point)
local notation "down_" => Descent D h x y u l₀ pre pivot post R U sd d

theorem Descent.geometry (start : down_) (live : Point → Bool) :
    Ascend live oldSet_ newSet_ R U x y erase_ d := by
  have leaf := (paid_leaf start.leaf live 0 0).2
  exact ⟨leaf.clean.removal,start.lower,start.upper,leaf.report,start.dis,start.sep,
    upperVertices_subset _ (mem_upperChain.mp leaf.clean.visible),start.exposed⟩

theorem Descent.select (start : down_) : ∃i j,Selected h x y pivot.point i j := by
  have g := start.geometry (fun _ => true)
  obtain ⟨i,lower,_,first⟩ := start.open_.left.2 _ g.child.1.exposed
  obtain ⟨j,upper,held,second⟩ := start.open_.right.2 _ g.upper.1.exposed
  exact ⟨i,j,lower,upper,held,first,second⟩

theorem Descent.after (start : down_) (live : Point → Bool) (k : Storage) :
    Ascend live oldSet_ newSet_ R U (x.movedTo k) (y.movedTo k) erase_ d := by
  have g := start.geometry live
  exact ⟨g.removal,g.first,g.second,g.packet,g.low,g.high,g.present,g.hit⟩

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
