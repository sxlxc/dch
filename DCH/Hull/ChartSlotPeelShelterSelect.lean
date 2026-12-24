module

public import DCH.Hull.ChartSlotPeelShelterGuarded
public import DCH.Hull.ChartSlotGroveIndexDispatch
import Mathlib.Tactic

/-! The same cache contract for either form of repair. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
open Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index (Anchors)
open Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand
open Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire (pair)
variable {W Z Y : List Cell} {end_ : Word}

namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Trim
open March
variable {x y z q : Point} {edge barrier : Option Point} {P Q seen skipped U V : List Point} {t : Local}

open Compact.Init

def selectedArena (shortcut : Bool) := if shortcut then guardedArena else indexedArena

def chargedList (shortcut : Bool) (bad : List Point) : List Point :=
  if shortcut then [] else bad

theorem selectedArena_runs {shortcut : Bool} (initial : Stored D dir l r A B I (locate es) s.heap)
    (ready : Ready m I dir l r A B es) (eq : s.heap=m.heap)
    (slot : s.reg 0=.ptr i)
    (entry : FingerTree.Code.read s.heap i 3=some (.ptr (locate es p)))
    (packet : Packet D s.heap L (s.reg 1))
    (legal : LegalReplace I d p L) (gone : p∉L) (away : p∉I.side (!d))
    (dis : exclusive target_) (private_ : ∀q∈L,D.base q∉[dir,l,r])
    (positions : ArenaEdit.Positions s A B W Z p d L)
    (path : Receipt I d p L skipped) (safe : shortcut=true → fresh_=[]) :
    ∃t loc,(selectedArena shortcut).Runs s t (1159+368*L.length+371*(fresh_).length+320*(chargedList shortcut skipped).length)
      (s.size+2*L.length+(fresh_).length) ∧
      ArenaResult D s t dir l r A B es I d p L (locate es) loc ∧ OutputOwned s t dir l r A B es ∧
      ∃xs ys,Stored D dir l r xs ys target_ loc t.heap ∧ Anchors t.heap xs ys W Z := by
  cases shortcut
  · exact indexedArena_runs initial ready eq slot entry packet legal gone away dis private_ positions path
  simpa [selectedArena,chargedList] using
    guardedArena_runs initial ready eq slot entry packet legal gone away dis private_ positions (safe rfl)

end Zig.Trim

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
