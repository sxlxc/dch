module

public import DCH.Hull.ChartSlotGroveIndexStrike
public import DCH.Hull.ChartSlotGroveFixed
import Mathlib.Tactic

/-! A rebuilt terminal pair suffices for the entire represented return, including the packed renaming. -/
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

/-- The local obligation on the actual bottom Replace. It only concerns
the terminal pair. The edited side is a singleton. -/
def TerminalClosure (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) : Prop :=
  ∀{H K L : Rows 9} {node : ℕ} {x : Vertex} {n : ℕ} {s t : Descent.Machine}
    {e : Destination hs ranks d p K} {S : Finset Point} {last : Block rep},
    Replaced hs ranks d p H node x n s t L e S →
    last.lines=e.scene.lines → last.weight=e.scene.leftBlock.weight+e.scene.rightBlock.weight →
    Edited hs ranks d p H e.heap L e.scene.root last

theorem initial_tracked (ok : Protection hs ranks d p Sound)
    (base : TerminalClosure hs ranks d p)
    (res : Replaced hs ranks d p H node x n src dst L e out.lines)
    (spine : Spine hs ranks d p K H node x n H .nil e out) :
    Tracked hs ranks d p H node x out n (caller dst L) Sound := by
  obtain ⟨a,done_⟩ := res.run
  obtain ⟨last,go,pts,size⟩ := spine.track done_ .done
  have sound := ok.initial res
  refine ⟨e.heap,e.scene.root,e.scene.x,last,?_,?_,terminal done_,res.localPaths,
    base res pts size,?_⟩
  · change Track hs ranks d p L H node x out e.heap e.scene.root e.scene.x (dst.reg 8) last n
    rw [res.parent]
    simpa only [Nat.zero_add] using go
  · rw [pts];exact done_.window rfl rfl rfl rfl
  rw [pts];exact sound

theorem Exit.restored (ok : Protection hs ranks d p Sound)
    (base : TerminalClosure hs ranks d p)
    (res : Replaced hs ranks d p H node x n src dst L e out.lines)
    (spine : Spine hs ranks d p K H node x n H .nil e out)
    (sent : Exit hs ranks d p H node x out.lines n e.scene.lines (caller dst L) J xs work)
    (tree : Family hs ranks ∅ d H out node X) (hit : p∈out.lines) :
    ∃Y,Family hs ranks ∅ d J ((BlockState.primary hs).erase out p).ret node Y := by
  obtain ⟨z,go,path,g,image,fixed⟩ := sent.trace
  obtain ⟨A,root⟩ := path.families ok (initial_tracked ok base res spine)
  have held (i) (hi : i∈H.keys) := fixed i (res.keys hi)
  have now := root.rename image (fun i hi => held i (tree.controller hi))
  rw [held node (read_live tree.current.thread.forward.1)] at now
  refine ⟨_,now.change ?_⟩
  intro x hx
  rw [show ((BlockState.primary hs).erase out p).ret.lines=out.lines.erase p from
    (BlockState.eraseCall hs out p).property.set_eq hit] at hx
  exact (held _ (tree.base (Finset.mem_erase.mp hx).2)).symm

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
