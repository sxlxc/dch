module

public import DCH.Hull.ChartSlotPeelShelterStrike
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! Terminal replacement needs no initial-link proof because its weight is exactly two. -/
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


variable {L D : Rows 9} {n : ℕ} {out prior : Block rep} {z : Vertex}
  {Sound : Rows 9 → Rows 9 → Finset Point → Prop}


variable {l : Block rep}
open JoinDelete.Physical.JoinFork (extends_mem)
variable {work : ℕ} {xs : List (Finset Point)}

open Descent (Machine Untouched marker Search)
open Lift (Kept)
open SingletonEdit.Join (potential)
variable {src dst end_ : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {e : Destination hs ranks d p K}

open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve before after : ℕ}

set_option maxRecDepth 4096 in
theorem linked_start
    (res : Replaced hs ranks d p H node x n src dst L e out.lines)
    (spine : LinkedDescent hs ranks d p K H node x n H .nil e out funds) :
    ∃bank,Returning hs ranks d p H node x out n (caller dst L) Prepare.Sound e.scene.lines bank False funds
      (28000*((packet e.scene.lines p).length+1)) := by
  obtain ⟨a,done_⟩ := res.run
  obtain ⟨last,bank,cash,go,pts,size,bound,pay⟩ := spine.track done_ .done
  have sound := (protection hs ranks d p).initial res
  obtain ⟨A,tree⟩ := terminalClosure hs ranks d p res pts size
  have tiny := InstalledTree.small tree ((BlockState.eraseCall hs last p).property.weight.le.trans bound)
  refine ⟨bank,stable,e.heap,e.scene.root,e.scene.x,last,cash,7000*credit (((BlockState.primary hs).erase last p).ret.lines),?_,pts,?_,terminal done_,res.localPaths,
    ⟨A,tiny⟩,?_,False.elim,?_⟩
  · change LinkedTrack hs ranks d p L H node x out e.heap e.scene.root e.scene.x (dst.reg 8) last n bank funds cash
    rw [res.parent]
    simpa only [Nat.zero_add] using go
  · rw [pts];exact done_.window rfl rfl rfl rfl
  · rw [pts];exact sound
  have hit : p∈last.lines := pts.symm ▸ upperVertices_subset _ (mem_upperChain.mp e.scene.hit)
  rw [show ((BlockState.primary hs).erase last p).ret.lines=last.lines.erase p from
    (BlockState.eraseCall hs last p).property.set_eq hit,pts]
  have drop : credit (e.scene.lines.erase p)+4*((packet e.scene.lines p).length+1)=credit e.scene.lines :=
    JoinDelete.ReplyPath.release e.scene.hit
  omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
