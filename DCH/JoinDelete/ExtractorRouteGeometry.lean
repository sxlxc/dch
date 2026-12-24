module

public import DCH.JoinDelete.ExtractorRouteFee
import Mathlib.Tactic

/-! Geometric propagation for both side choices. A removal in a subtree determines the two successive legal packets. -/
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

open Merger.Physical.BridgeCode (exclusive)
variable {ans out : CallResult Cache} {x' y' : Site} {j : ℕ} {v : Local}

variable {S T R U : Finset Point} {live : Point → Bool}

/-- S is the edited subtree. The point is visible two levels up.
Neither of the two merger legalities is an input. -/
structure Ascend (live : Point → Bool) (S T R U : Finset Point)
    (x y : Site) (e : Request) (d : Bool) : Prop where
  removal : Removal live S T e.point
  first : x.input=inputsAt e.side S R
  second : y.input=inputsAt d (S∪R) U
  packet : e.packet=newlyVisible S T
  low : Disjoint S R
  high : Disjoint (S∪R) U
  present : e.point∈S
  hit : e.point∈UpperChain (S∪R∪U)


theorem Ascend.child (g : Ascend live S T R U x y e d) :
    LegalReplace x.input e.side e.point e.packet ∧
    exclusive (e.next x.input) ∧ e.next x.input=inputsAt e.side T R ∧
    e.output x.input=newlyVisible (S∪R) (T∪R) := by
  have visible : e.point∈UpperChain (S∪R) := mem_upperChain.mpr (mem_vertexFinset.mp
    (visible_in_child Finset.subset_union_left (Finset.mem_union_left R g.present)
      (mem_vertexFinset.mpr (mem_upperChain.mp g.hit))))
  obtain ⟨legal,next⟩ := g.removal.legal_call e.side visible g.present
  have eq : e.next x.input=inputsAt e.side T R := by rw [Request.next,g.first,g.packet,next]
  refine ⟨by rw [g.first,g.packet];exact legal,?_,eq,?_⟩
  · rw [eq]
    exact Paper.Refresh.disjoint_sources _ (g.low.mono_left g.removal.subset)
  · rw [Request.output,eq,g.first,Inputs.report,inputsAt_visible,inputsAt_visible]
    rfl

theorem Ascend.upper (g : Ascend live S T R U x y e d) :
    LegalReplace y.input d e.point (e.output x.input) ∧
    exclusive (y.input.replace d e.point (e.output x.input)) ∧
    y.input.replace d e.point (e.output x.input)=inputsAt d (T∪R) U ∧
    y.input.report (y.input.replace d e.point (e.output x.input))=
      newlyVisible (S∪R∪U) (T∪R∪U) := by
  have mid := g.removal.union (Finset.disjoint_left.mp g.low g.present)
  obtain ⟨legal,next⟩ := mid.legal_call d g.hit (Finset.mem_union_left R g.present)
  rw [g.second,g.child.2.2.2]
  refine ⟨legal,?_,next,?_⟩
  · rw [next]
    exact Paper.Refresh.disjoint_sources _ (g.high.mono_left mid.subset)
  · rw [next,Inputs.report,inputsAt_visible,inputsAt_visible]
    rfl

end Site

end Routed

end DCH.JoinDelete.Physical.ExtractorGate
