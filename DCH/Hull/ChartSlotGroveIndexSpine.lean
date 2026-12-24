module

public import DCH.Hull.ChartSlotGroveIndexWeighed
import Mathlib.Tactic

/-! Turn a weighted descent into the precise suspended stack used on return. -/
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

/-- Descent trace carrying weight observations at every visited pair,
including the bottom pair where the selected operand is a singleton. -/
inductive Spine (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (K : Rows 9) :
    Rows 9 → ℕ → Vertex → ℕ → Rows 9 → Word → Destination hs ranks d p K → Block rep → Prop
  | halt {H : Rows 9} {out : Block rep} (v : Layer hs ranks d p H)
      (base : Vertical v.prior (d.base p) v.nodeOf v.z.addr 0)
      (more : Extends H K) (w : Word) (points : out.lines=v.lines)
      (size : out.weight=v.leftBlock.weight+v.rightBlock.weight) :
      Spine hs ranks d p K H v.root v.x 0 K w ⟨H,v,base,more,w⟩ out
  | push {H J : Rows 9} {w : Word} {n : ℕ} {dest : Destination hs ranks d p K} {out : Block rep}
      (v : Layer hs ranks d p H) (tail : Trail hs ranks d p v.prior v.nodeOf v.z (n+1) v.chosen.lines)
      (points : out.lines=v.lines) (size : out.weight=v.leftBlock.weight+v.rightBlock.weight)
      (more : Extends H J)
      (back : FingerTree.Code.read K v.x.addr 4=some w)
      (next_ : FingerTree.Code.read K v.y.addr 4=some (.ptr v.x.addr))
      (step : Spine hs ranks d p K v.prior v.nodeOf v.z n (v.stack J w) (.ptr v.y.addr) dest v.chosen) :
      Spine hs ranks d p K H v.root v.x (n+1) J w dest out

theorem Spine.reached (path : Spine hs ranks d p K H node x n J w e l) :
    Reached hs ranks d p K H node x n J w e l.lines := by
  induction path with
  | halt v base more w pts _ => rw [pts];exact .halt v base more w
  | push v tail pts _ more back next_ _ ih =>
    rw [pts];exact .push v tail more back next_ ih

theorem Spine.track {a i : ℕ}
    (path : Spine hs ranks d p K H node x n J w e l)
    (done_ : e.Complete src dst L)
    (start : Track hs ranks d p L D i z out H node x w l a) :
    ∃last : Block rep,Track hs ranks d p L D i z out e.heap e.scene.root e.scene.x e.back last (a+n) ∧
      last.lines=e.scene.lines ∧ last.weight=e.scene.leftBlock.weight+e.scene.rightBlock.weight := by
  induction path generalizing a with
  | halt v base more w pts size => exact ⟨_,start,pts,size⟩
  | push v tail pts size more back next_ path ih =>
    have top := dormant v more back next_ path.reached done_
    simpa only [Nat.succ_add,Nat.add_succ] using ih done_ (.more v start pts size top)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
