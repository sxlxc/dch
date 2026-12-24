module

public import DCH.Hull.ChartSlotPeelAnchorCall
public import DCH.Hull.ChartSlotPeelShelterUpdate
import Mathlib.Tactic

/-! Recover the resident book from either description of the same private input rows. -/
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

local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)

open Merger.Physical.SharedHandle.Alignment (locate)
open JoinDelete (inputsAt)
open Charged (Ledger JoinCall)
open Merger.Physical.PaperReplace.Direct.Junction.Gaps
variable {e e' : Ledger} {ticks high : ℕ}
local notation "input_" => (packet v.chosen.lines p)
local notation "lowerRate" => (Compact.Zig.Port.Anchor.rate Books.rate)
local notation "lowerSpace" => (Compact.Zig.Port.Anchor.capacity Books.rate)
variable {m n : FingerTree.Code.Memory} {es : List Merger.Physical.SharedHandle.Alignment.Item}

private theorem same_handles
    (one : Merger.Physical.SharedHandle.Creation.Ready m I dir i j A B es)
    (two : Merger.Physical.SharedHandle.Creation.Indexed n I dir ll rr P Q loc)
    (heap : m.heap=n.heap) (ok : e.valid I loc) :
    e.valid I (locate es) := by
  have left : i=ll := by
    have eq := one.roots.leftHeader
    rw [heap,two.roots.leftHeader] at eq
    exact Word.ptr.inj (Option.some.inj eq.symm)
  have right : j=rr := by
    have eq := one.roots.rightHeader
    rw [heap,two.roots.rightHeader] at eq
    exact Word.ptr.inj (Option.some.inj eq.symm)
  subst ll rr
  have lhs := same_cells (heap ▸ one.roots.leftSource) two.roots.leftSource
  have rhs := same_cells (heap ▸ one.roots.rightSource) two.roots.rightSource
  subst P Q
  apply ok.change
  intro q hq
  have mem := Compact.points_of_ready one hq
  obtain ⟨⟨_,valid⟩,back,_⟩ := one.indexed.refs q mem
  obtain ⟨side,x,hx,_⟩ := valid.owned
  have old := back side x hx
  rw [heap,(two.refs q mem).2.1 _ _ hx] at old
  exact Word.ptr.inj (Option.some.inj old.symm)

def Managed (q : Wire.Mounted H J d S T A B i j child leaf root) (e : Ledger) :=
  e.valid (inputsAt false S T) (locate q.fork.lowerCache.entries)

theorem managed (q : Wire.Mounted H J d S T A B i j child leaf root)
    (top : JoinLevel.Root J child dir i j X)
    (stored : Compact.Stored d dir ll rr P Q (inputsAt false S T) loc J)
    (ok : e.valid (inputsAt false S T) loc) : Managed q e := by
  have eq := Option.some.inj (top.data.symm.trans q.lowerLevel.data)
  have same : dir=q.fork.childDir := Word.ptr.inj (congrFun eq 0)
  subst dir
  obtain ⟨_,indexed⟩ := stored.1.index
  exact same_handles q.lower_ready indexed rfl ok

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
