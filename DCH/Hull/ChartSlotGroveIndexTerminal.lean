module

public import DCH.Hull.ChartSlotGroveIndexClimb
import Mathlib.Tactic

/-! Both the terminal pair and each interior return preserve every surviving public shell of their old output. -/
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
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

open SingletonEdit (Counted)
open SingletonEdit.Upper (scope)
open SingletonEdit.Patch (Installed)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload firstWord ptr headAddr)
open Merger.Physical.SharedHandle (base_copy)

variable {pre post Xs Ys : List Merger.Physical.Cell} {ls : List Point}

open Merger.Physical.BridgeCode (Script Atom ops)
variable {Y E F : List Merger.Physical.Cell}


namespace Operand
open Merger.Physical.SourceSplice (setField set_keys set_read Links nextAt nextAt_head links_append lastWord_head)
open Wire (marked Scanned marked_read)
open Merger.Physical.SharedHandle.Retained (read_live)

variable {c : Store 16 9} {lo hi : Word}




open JoinDelete.Physical
open JoinDelete.Physical.ForkPath.Borrowed
open JoinDelete (inputsAt)
open Merger.Physical (Base)


local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)

namespace Index

open Merger.Physical.SharedHandle (Owners)
open Merger.Physical.SharedHandle.Creation (Ready)
open Merger.Physical.SharedHandle.Alignment (Item)
open Merger.Physical.BridgeCode (assign)
open Wire (Fixed Begun Scanned)
variable {m : FingerTree.Code.Memory} {I : Merger.Inputs} {entries : List Merger.Physical.SharedHandle.Alignment.Item}
    {P Q : List Vertex}


def From (H K : Rows 9) (node : ℕ) (p : Point) :=
  ∀Y,Thread H node Y → Preserved K node Y p

theorem from_old (before : Thread H node X) (keep : Preserved K node X p) :
    From H K node p := by
  intro Y prior U rows y hy ne
  have heads := Option.some.inj ((Wire.thread_head before).symm.trans (Wire.thread_head prior))
  have ids := Compact.same_ids before.cells prior.cells heads
  have mem := List.mem_map_of_mem (f:=Merger.Physical.Cell.addr) hy
  rw [←ids] at mem
  obtain ⟨z,hz,addr⟩ := List.mem_map.mp mem
  have one := Merger.Physical.SourceSplice.Chain.hasPayload prior.cells hy
  have two := Merger.Physical.SourceSplice.Chain.hasPayload before.cells hz
  have pt := Merger.Physical.SourceSplice.shell_same two one addr
  have base : z.base=y.base := Word.ptr.inj (Option.some.inj
    ((show Wire.word H y.addr 0=some (.ptr z.base) by rw [←addr];exact two.1).symm.trans one.1))
  have same : z=y := by cases z;cases y;simp_all only
  exact keep U rows y (same ▸ hz) ne

theorem Went.retain (out : Went v w s c skipped) : From H c.heap v.root p :=
  from_old v.pair.parent.level out.survivors

theorem terminal {e : Destination hs ranks d p K} {a b : Descent.Machine}
    (old : e.Complete a b L) : From e.heap L e.scene.root p := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,snd,_⟩ := old.result.path.records
  exact from_old e.scene.pair.parent.level (preserved snd.body.counted.chain snd.active e.scene.px)

end Index
end Operand
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
