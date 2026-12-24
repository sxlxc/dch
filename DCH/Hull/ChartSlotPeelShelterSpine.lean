module

public import DCH.Hull.ChartSlotPeelShelterPeer
public import DCH.Hull.ChartSlotGroveIndexTracked

public import DCH.Hull.ChartSlotGrovePortalLoop
import Mathlib.Tactic

/-! Preserve the activation reserve of the still suspended parents through a charged return. -/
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


open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve before after : ℕ}
variable {bank : ℕ}

inductive LinkedTrack (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (L : Rows 9)
    (H : Rows 9) (node : ℕ) (x : Vertex) (out : Block rep) :
    Rows 9 → ℕ → Vertex → Word → Block rep → ℕ → ℕ → ℕ → ℕ → Prop
  | done {funds : ℕ} : LinkedTrack hs ranks d p L H node x out H node x .nil out 0 0 funds funds
  | more {J : Rows 9} {back : Word} {n coins funds held chosen extra : ℕ} {parent : Block rep} (v : Layer hs ranks d p J)
      (prior : LinkedTrack hs ranks d p L H node x out J v.root v.x back parent n coins funds held)
      (other : OtherInstalled v v.prior extra)
      (supply : chosen+extra+7000*credit v.lines+7*pendingCredit v.pair≤held)
      (mode : InstalledPair v.pair)
      (points : parent.lines=v.lines)
      (weight : parent.weight=v.leftBlock.weight+v.rightBlock.weight)
      (dormant : Dormant v L back) :
      LinkedTrack hs ranks d p L H node x out v.prior v.nodeOf v.z (.ptr v.y.addr) v.chosen (n+1) (pendingCredit v.pair+coins) funds chosen

theorem LinkedTrack.track (go : LinkedTrack hs ranks d p L H node x out K j z w prior n bank funds held) :
    Track hs ranks d p L H node x out K j z w prior n := by
  induction go with
  | done => exact .done
  | more v _ _ _ _ pts size top ih => exact .more v ih pts size top

theorem LinkedTrack.renew (go : LinkedTrack hs ranks d p L H node x out K j z w prior n bank funds held)
    (outside : ∀i∈L.keys,i∉K.keys → D.lookup i=L.lookup i)
    (coords : ∀c,Merger.Physical.Base L c → Merger.Physical.Base D c) :
    LinkedTrack hs ranks d p D H node x out K j z w prior n bank funds held := by
  induction go with
  | done => exact .done
  | more v _ other supply rec_ pts size top ih =>
    refine .more v (ih ?_) other supply rec_ pts size (top.renew ?_ coords)
    · exact fun i hi off => outside i hi fun mem =>
        off (JoinFork.extends_mem v.pair.extends_ mem)
    exact fun i hi own => outside i hi (v.pair.fresh_ _ own)


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
