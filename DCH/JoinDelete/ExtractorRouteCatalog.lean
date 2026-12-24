module

public import DCH.JoinDelete.ExtractorRouteExit
import Mathlib.Tactic

/-! Creation extends a valid directory of point bases and stacks on the caller heap. -/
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

open LocatorStack (Stack BatchFrame After region)
open ExtractorInstall (PointsAt)
variable {slots : Point → List ℕ} {S : Finset Point} {node : ℕ} {c : Cell}

variable {n : Mem} {U : Finset Point}
local notation "levels_" => Levels D h x y n l r S U A B

variable {m : Mem}
local notation "attached_" => Attached D h x y n l r S U A B slots m

variable {F : Finset Point}

def Based (D : Physical.Directory) (h : Storage) (F : Finset Point) (slots : Point → List ℕ) :=
  ∀p∈F,Base h ⟨0,D.base p,p⟩ ∧ Stack h (D.base p) (slots p)

theorem Levels.original (setup : levels_) (prior : Based D h F slots) :
    Index D x y slots F := by
  have ext : Extends h x.heap := by rw [setup.heap];exact setup.old
  intro q hq
  obtain ⟨⟨row,lk,px,py⟩,stack⟩ := prior q hq
  have carried := JoinFork.stack_extend stack ext
  refine ⟨⟨row,ext _ _ lk,px,py⟩,carried,?_⟩
  intro j hj
  have prev := JoinFork.stack_live stack _ hj
  exact ⟨JoinFork.stack_live carried _ hj,setup.opened.left.1 _ prev,setup.opened.right.1 _ prev⟩

theorem Attached.catalog (act : attached_) (prior : Based D h (S∪U) slots) :
    Index D (x.movedTo m.heap) (y.movedTo m.heap) (added (added slots A) B) (S∪U) := by
  obtain ⟨k,fr,low,post⟩ := act.changed
  have setup := act.setup
  have old := setup.original prior
  have a : Delivered x y D h (UpperChain S) (head A) A :=
    ⟨by rw [setup.heap];exact setup.left.chain,rfl,setup.left.points,
      JoinFork.points_nodup setup.left,setup.left.handles,setup.newA⟩
  have b : Delivered y x D h (UpperChain (S∪U)) (head B) B :=
    ⟨by rw [←setup.opened.pair.same,setup.heap];exact setup.right.chain,rfl,setup.right.points,
      JoinFork.points_nodup setup.right,setup.right.handles,setup.newB⟩
  rw [←setup.heap] at fr
  have available (c) (hc : c∈A) : Indexed D x y slots c.point := old _ (Finset.mem_union_left _
    (upperVertices_subset _ (mem_upperChain.mp (a.data ▸ List.mem_map_of_mem hc))))
  have mid : Index D (x.movedTo k) (y.movedTo k) (added slots A) (S∪U) :=
    fun q hq => a.extendIndex available fr low (old q hq)
  rw [setup.opened.pair.same] at fr
  have b' := b.afterBatch fr
  have other (c) (hc : c∈B) := (mid c.point
    (upperVertices_subset _ (mem_upperChain.mp (b.data ▸ List.mem_map_of_mem hc)))).flip rfl
  intro q hq
  exact (b'.extendIndex other post act.published ((mid q hq).flip rfl)).flip rfl

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
