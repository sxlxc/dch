module

public import DCH.Hull.ChartSlotGroveIndexTerminal
public import DCH.Hull.ChartSlotGroveLiftPacked
import Mathlib.Tactic

/-! The indexed return stack projects to the ordinary stack and retains the old children at every saved frame. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}

open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

open SingletonEdit.Join (potential)


open Merger.Physical.SourceSplice (firstWord headAddr ptr)
open JoinDelete.Physical
variable {v : Layer hs ranks d p H} {src dst : ExtractorMove.Mem} {back : Word}

namespace Prepare.Operand.Index
open Upward (flag flag_runs live checked guard activation reports)
open PointerMachine.RecordFields
open JoinDelete.ReplyPath (Pending volume remaining balance credit reply)
variable {bad : List Point} {work : ℕ} {mid : ExtractorMove.Mem} {xs : List (Finset Point)}


/-- A suspended call stack whose pending source shells are all indexed. -/
inductive Route (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (L : Rows 9)
    (H : Rows 9) (node : ℕ) (x : Merger.Physical.Cell) (S : Finset Point) :
    Rows 9 → ℕ → Merger.Physical.Cell → Word → Finset Point → ℕ → Prop
  | done : Route hs ranks d p L H node x S H node x .nil S 0
  | more {J : Rows 9} {back : Word} {n : ℕ} (v : Layer hs ranks d p J)
      (prior : Route hs ranks d p L H node x S J v.root v.x back v.lines n)
      (dormant : Dormant v L back) (indexed : Old v) :
      Route hs ranks d p L H node x S v.prior v.nodeOf v.z (.ptr v.y.addr) v.chosen.lines (n+1)

theorem snoc (go : Stack hs ranks d p L K node x w S J j z back T n)
    (v : Layer hs ranks d p J) (root : j=v.root) (cell : z=v.x) (lines : T=v.lines)
    (last : Dormant v L back) :
    Stack hs ranks d p L K node x w S v.prior v.nodeOf v.z (.ptr v.y.addr) v.chosen.lines (n+1) := by
  induction go with
  | done => subst_vars;exact .push v last .done
  | push u top _ ih => exact .push u top (ih v root cell lines last)

theorem Route.stack (go : Route hs ranks d p L H node x S K j z back T n) :
    Stack hs ranks d p L H node x .nil S K j z back T n := by
  induction go with
  | done => exact .done
  | more v _ top _ ih => exact snoc ih v rfl rfl rfl top

theorem Route.renew (go : Route hs ranks d p L H node x S K j z back T n)
    (outside : ∀i∈L.keys,i∉K.keys → D.lookup i=L.lookup i)
    (coords : ∀c,Merger.Physical.Base L c → Merger.Physical.Base D c) :
    Route hs ranks d p D H node x S K j z back T n := by
  induction go with
  | done => exact .done
  | more v _ top old ih =>
    refine .more v (ih ?_) (top.renew ?_ coords) old
    · exact fun i hi off => outside i hi fun mem =>
        off (JoinFork.extends_mem v.pair.extends_ mem)
    exact fun i hi own => outside i hi (v.pair.fresh_ _ own)

structure Current (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (H : Rows 9)
    (node : ℕ) (x : Merger.Physical.Cell) (S : Finset Point)
    (n : ℕ) (T : Finset Point) (src : ExtractorMove.Mem) : Prop where
  up : ∃K j z,Route hs ranks d p src.heap H node x S K j z (src.reg 8) T n ∧
    Window d p T j src ∧ From K src.heap j p

theorem Current.ordinary (cur : Current hs ranks d p H node x S n T src) :
    Returning hs ranks d p H node x S n T src := by
  obtain ⟨_,_,_,go,win,_⟩ := cur.up
  exact ⟨_,_,_,go.stack,win⟩

theorem Current.ready (cur : Current hs ranks d p H node x S n T src) :
    Current hs ranks d p H node x S n T (checked src) := by
  obtain ⟨J,j,z,path,⟨header,rows⟩,gone⟩ := cur.up
  exact ⟨J,j,z,path,⟨header,rows⟩,gone⟩

end Prepare.Operand.Index

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
