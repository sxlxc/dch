module

public import DCH.Hull.ChartSlotGroveIndexEdited
public import DCH.Hull.ChartSlotGrovePortalLoop
import Mathlib.Tactic

/-! Carry the actual block at every suspended layer and separate the frame obligation from the upward execution. -/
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

structure Protection (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ) (d : JoinDelete.Physical.Directory)
    (p : Point) (Sound : Rows 9 → Rows 9 → Finset Point → Prop) : Prop where
  sibling : ∀{K H J : Rows 9} (v : Layer hs ranks d p H),
    Sound K J v.chosen.lines → Extends H K → OtherTree v (slice K v.prior J)
  turn : ∀{K H : Rows 9} {v : Layer hs ranks d p H} {w : Word}
    {s t : Store 16 9} {skipped : List Point},
    Sound K s.heap v.chosen.lines → Extends H K → Went v w s t skipped →
    s.heap.keys ⊆ t.heap.keys → Sound K t.heap v.lines
  initial : ∀{K D L : Rows 9} {node : ℕ} {x : Vertex} {n : ℕ} {s t : Descent.Machine}
    {e : Destination hs ranks d p D} {S : Finset Point},
    Replaced hs ranks d p K node x n s t L e S → Sound K L e.scene.lines
  forget : ∀{K J S}, Sound K J S → OutsideTree K J S

/-- Save the original block of every pending turn, so that the return
can reconstruct each `Family` at its exact functional deletion. -/
inductive Track (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (L : Rows 9)
    (H : Rows 9) (node : ℕ) (x : Vertex) (out : Block rep) :
    Rows 9 → ℕ → Vertex → Word → Block rep → ℕ → Prop
  | done : Track hs ranks d p L H node x out H node x .nil out 0
  | more {J : Rows 9} {back : Word} {n : ℕ} {parent : Block rep} (v : Layer hs ranks d p J)
      (prior : Track hs ranks d p L H node x out J v.root v.x back parent n)
      (points : parent.lines=v.lines)
      (weight : parent.weight=v.leftBlock.weight+v.rightBlock.weight)
      (dormant : Dormant v L back) :
      Track hs ranks d p L H node x out v.prior v.nodeOf v.z (.ptr v.y.addr) v.chosen (n+1)

theorem Track.route (go : Track hs ranks d p L H node x out K j z w prior n) :
    Route hs ranks d p L H node x out.lines K j z w prior.lines n := by
  induction go with
  | done => exact .done
  | more v _ pts _ top ih =>
    rw [pts] at ih
    exact .more v ih top v.index.current

theorem Track.renew (go : Track hs ranks d p L H node x out K j z w prior n)
    (outside : ∀i∈L.keys,i∉K.keys → D.lookup i=L.lookup i)
    (coords : ∀c,Merger.Physical.Base L c → Merger.Physical.Base D c) :
    Track hs ranks d p D H node x out K j z w prior n := by
  induction go with
  | done => exact .done
  | more v _ pts size top ih =>
    refine .more v (ih ?_) pts size (top.renew ?_ coords)
    · exact fun i hi off => outside i hi fun mem =>
        off (JoinFork.extends_mem v.pair.extends_ mem)
    exact fun i hi own => outside i hi (v.pair.fresh_ _ own)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
