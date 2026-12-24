module

public import DCH.Hull.ChartSlotPeelAnchorPeer
public import DCH.Hull.ChartSlotPeelShelterApplied
public import DCH.Hull.ChartSlotGrovePeerSibling
public import DCH.Hull.ChartSlotGroveIndexWeighed
public import DCH.Hull.ChartSlotGrovePortalEntry
import Mathlib.Tactic

/-! The pending stack retains a context of untouched books around the edited subtree. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index.Priced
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


open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve before after : ℕ}

open Charged (Ledger)
open Compact.Zig.RimDelete (count_delta visible_count)
open JoinDelete (inputsAt)
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
local notation "size_" => Compact.Zig.RimDelete.count
local notation "lowerRate" => (Compact.Zig.Port.Anchor.rate Books.rate)
local notation "lowerSpace" => (Compact.Zig.Port.Anchor.capacity Books.rate)
local notation "input_" => (packet v.chosen.lines p)
variable {e e' : Ledger} {ticks high : ℕ}
variable {rate : ℕ} {st : Option Ledger}

variable {r : Block rep}
variable {db da lb rb : Archive}

variable {socket : Archive → Archive}
variable {bank : ℕ}

inductive Frames (rate : ℕ) (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (L : Rows 9)
    (H : Rows 9) (node : ℕ) (x : Vertex) (out : Block rep) :
    Rows 9 → ℕ → Vertex → Word → Block rep → ℕ → (Archive → Archive) → ℕ → ℕ → Prop
  | done {funds : ℕ} : Frames rate hs ranks d p L H node x out H node x .nil out 0 id funds funds
  | more {J : Rows 9} {back : Word} {old : Option Ledger} {peer : Archive} {socket : Archive → Archive} {n funds held chosen extra : ℕ} {parent : Block rep} (v : Layer hs ranks d p J)
      (prior : Frames rate hs ranks d p L H node x out J v.root v.x back parent n socket funds held)
      (other : Sibling rate v v.prior peer extra)
      (supply : chosen+extra+rate*credit v.lines+creditAt rate v.before old≤held)
      (mode : Attached v.pair old)
      (points : parent.lines=v.lines)
      (weight : parent.weight=v.leftBlock.weight+v.rightBlock.weight)
      (dormant : Dormant v L back) :
      Frames rate hs ranks d p L H node x out v.prior v.nodeOf v.z (.ptr v.y.addr) v.chosen (n+1) (socket ∘ plug v.side old peer) funds chosen

theorem Frames.track (go : Frames rate hs ranks d p L H node x out K j z w prior n socket funds held) :
    Track hs ranks d p L H node x out K j z w prior n := by
  induction go with
  | done => exact .done
  | more v _ _ _ _ pts size top ih => exact .more v ih pts size top

theorem Frames.renew (go : Frames rate hs ranks d p L H node x out K j z w prior n socket funds held)
    (outside : ∀i∈L.keys,i∉K.keys → D.lookup i=L.lookup i)
    (coords : ∀c,Merger.Physical.Base L c → Merger.Physical.Base D c) :
    Frames rate hs ranks d p D H node x out K j z w prior n socket funds held := by
  induction go with
  | done => exact .done
  | more v _ other supply rec_ pts size top ih =>
    refine .more v (ih ?_) other supply rec_ pts size (top.renew ?_ coords)
    · exact fun i hi off => outside i hi fun mem =>
        off (JoinFork.extends_mem v.pair.extends_ mem)
    exact fun i hi own => outside i hi (v.pair.fresh_ _ own)


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index.Priced
