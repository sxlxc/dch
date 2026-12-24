module

public import DCH.Hull.ChartSlotPeelShelterFast
import Mathlib.Tactic

/-! The same optimization for the second merger, whose other child is empty. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
open PointerMachine Merger Merger.Physical Merger.Physical.BridgeCode FingerTree.Code
open Merger.Physical.SourceSplice
open scoped Classical

variable {h k : Storage} {w : Word} {ids xs : List ℕ}

open JoinDelete.Physical.ForkPath.Borrowed
open JoinDelete.Physical.ExtractorMove (Local)
open Merger.Physical.SharedHandle.Alignment (locate Item)
open Merger.Physical.SharedHandle.Creation (Ready)
open JoinDelete.Physical.ForkPath (Packet)
open JoinDelete.Physical.ForkPath.Borrowed.Compact
variable {D : JoinDelete.Physical.Directory} {s t : Store 16 9}
    {m : FingerTree.Code.Memory} {dir l r i : ℕ} {A B : List Cell} {es : List Item}
    {I : Inputs} {p : Point} {d : Bool} {L : List Point} {loc : Point → ℕ}


variable {P Q Y : List Cell} {first : Word}


def linkedCall : Routine 16 9 := Zig.Trim.arena.bank 6
def linkedCost (L report skipped : List Point) :=
  1166+357*L.length+371*report.length+320*skipped.length
local notation "fresh_" => (I.report (I.replace d p L))

theorem linkedCall_runs (s : Store 16 9) (source : Merger.Physical.SharedHandle.Creation.Ready m I dir l r A B es) (same : m.heap=s.heap)
    (warm : Compact.Stored D dir l r A B I (locate es) s.heap)
    (slot : s.reg 0=.ptr i) (entry : FingerTree.Code.read s.heap i 3=some (.ptr (locate es p)))
    (packet : Packet D s.heap L (s.reg 1)) (fresh : ∀q∈L,q∉I.points)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive (I.replace d p L))
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃skipped t loc,linkedCall.Runs s t (linkedCost L fresh_ skipped)
      (s.size+2*L.length+(fresh_).length) ∧
      Issued D s t dir l r A B es I d p L skipped loc := by
  have eq := public_current source (same ▸ warm.1.neighbors) (same ▸ warm.1.bridges)
  rw [same] at eq
  obtain ⟨skipped,path⟩ := Zig.Trim.receipt source legal away dis
  have gone : p∉L := fun h => fresh p h (upperVertices_subset _ (mem_upperChain.mp legal.exposed))
  obtain ⟨v,loc,go,out,returned⟩ := Zig.Trim.arena_runs (s:=sector s)
    warm source same.symm slot entry packet legal gone away dis private_ path
  have bank := Zig.Trim.arena.bank_runs (hold s) go
  unfold sector hold at bank
  rw [Store.extend_base] at bank
  refine ⟨skipped,v.extend (hold s),loc,bank.mono ?_ le_rfl,path,
    ⟨rfl,rfl,rfl,rfl⟩,out.frame,out.coords,out.size,?_,sector s,eq.symm,?_⟩
  · unfold linkedCost;omega
  · unfold sector;rw [Store.base_extend];exact returned
  · unfold sector;rw [Store.base_extend];exact out

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare
