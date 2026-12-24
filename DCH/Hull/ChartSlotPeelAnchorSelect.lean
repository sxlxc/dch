module

public import DCH.Hull.ChartSlotPeelAnchorGrowth
public import DCH.Hull.ChartSlotGrovePeerSibling
public import DCH.Hull.ChartSlotGroveIndexWeighed
public import DCH.Hull.ChartSlotGrovePortalEntry
import Mathlib.Tactic

/-! The archive for a family records a charged manager at the lower merger of every activated nonterminal pair. -/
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
def creditAt (rate : ℕ) (I : Merger.Inputs) : Option Ledger → ℕ
  | none => rate*(1+size_ I)
  | some e => e.phi

def Attached (q : Wire.Mounted H J d S T A B i j child leaf root) : Option Ledger → Prop
  | none => True
  | some e => Online q ∧ Managed q e

/-- The read follows the child's saved upward link to the lower merger, whose resident
   marker is maintained with its directory. -/
def select : Script 10 9 := ops [.read 8 2 9,.read 9 0 9]

theorem selection (pending : Dormant v s.heap w) (curr : s.reg 8=.ptr v.y.addr) :
    ∃a,(select.code 0).Runs (sector s) a 4 s.size ∧ a.reg 9=.ptr v.pair.fork.childDir := by
  obtain ⟨r,h,tag⟩ := Option.map_eq_some_iff.mp pending.forward.header
  let dst := (sector s).put 9 (.ptr v.pair.fork.childDir)
  have current : (sector s).reg 8=.ptr v.y.addr := curr
  have one : (sector s).heap.lookup v.y.addr=some r := h
  have two : (sector s).heap.lookup v.child=_ := pending.lowerLevel.data
  have rd : select.exec (sector s)=some dst := by
    unfold dst
    simp [select,ops,Script.exec,Atom.exec,Store.put,current,one,two,tag,JoinLevel.header]
  exact ⟨dst,(select.sound 0 rd).1,rfl⟩

def Visit (v : Layer hs ranks d p H) (st : Option Ledger) (s : Store 16 9)
    (next : Ledger) (c : Store 16 9) (ticks high : ℕ) :=
  (∃a,(select.code 0).Runs (sector s) a 4 s.size ∧ a.reg 9=.ptr v.pair.fork.childDir) ∧
    ∃cost,ticks=cost+8 ∧
      match st with
      | none => First v s next c cost high
      | some old => Climb v old s next c cost high


end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index.Priced
