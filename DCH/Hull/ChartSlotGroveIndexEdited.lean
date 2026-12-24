module

public import DCH.Hull.ChartSlotGroveIndexReassemble
public import DCH.Hull.ChartSlotGrovePortalOutside
import Mathlib.Tactic

/-! Maintain the actual post-delete primary block and all vertical paths through an indexed upward turn. -/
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

open Parametric
open Outer (Block)

variable {n : ℕ} {out : Block rep}
  (call : Turn (K:=K) (node:=node) (x:=x) (S:=S) (n:=n) v w s c skipped)

def Edited (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ) (d : JoinDelete.Physical.Directory)
    (p : Point) (ambient old current : Rows 9) (root : ℕ) (before : Block rep) :=
  ∃A,Family hs ranks ∅ d (slice ambient old current) ((BlockState.primary hs).erase before p).ret root A

include call in
theorem Turn.edited
    (ok : OutsideTree K s.heap v.chosen.lines)
    (reach : LocalPaths d K v.prior s.heap v.nodeOf)
    (child : Edited hs ranks d p K v.prior s.heap v.nodeOf v.chosen)
    (sibling : OtherTree v (slice K v.prior s.heap))
    (lines : out.lines=v.lines)
    (amount : out.weight=v.leftBlock.weight+v.rightBlock.weight) :
    Edited hs ranks d p K H c.heap v.root out ∧ LocalPaths d K H c.heap v.root ∧
      OutsideTree K c.heap v.lines := by
  obtain ⟨Z,chosen⟩ := child
  have prev := call.route.stack.enclosed
  have paths := turn_local call.toWent prev ok.keys call.surviving reach (ok.sibling prev)
  have current : p∈out.lines := lines.symm ▸ upperVertices_subset _ (mem_upperChain.mp v.hit)
  have eq : ((BlockState.primary hs).erase out p).ret.lines=v.lines.erase p :=
    ((BlockState.eraseCall hs out p).property.set_eq current).trans (congrArg (fun X => Finset.erase X p) lines)
  have fit : ((BlockState.primary hs).erase out p).ret.weight=v.leftBlock.weight+v.rightBlock.weight :=
    (BlockState.eraseCall hs out p).property.weight.trans amount
  have blank : Prepare.HeaderFields v :=
    ⟨v.index.lower_zero,v.index.upper_zero,v.index.lower_empty,v.index.upper_empty⟩
  exact ⟨call.reassemble ok.keys paths chosen
      ((BlockState.eraseCall hs v.chosen p).property.set_eq v.selected_point)
      (BlockState.eraseCall hs v.chosen p).property.weight sibling eq fit,
    paths,ok.turn prev blank call.toWent (Upward.growing_keys call.run climb_growing)⟩

theorem Edited.full (ok : Edited hs ranks d p H H K node out) :
    ∃A,Family hs ranks ∅ d K ((BlockState.primary hs).erase out p).ret node A := by
  simpa only [Edited,slice_all] using ok

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
