module

public import DCH.Merger.Machine.ScanPivotLinkedStep
public import DCH.Merger.Machine.ScanPivotHoldBound
import Mathlib.Tactic

/-! The resident splitter adds at most two nodes per fixed input row and one bounded handle per archived search slot. The extra potential and both supporting traversals have linear initial bounds. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {csp handle : ℕ} {slice : RepairSlice x}

open ClipAccess
variable {X Y : Finset Point} {w : Model I d X} {v : Model I d (I.side (!d)).toFinset}
local notation "changes_" => LegalReplace I d p L
local notation "editIn_" => Model.Interior w p lo hi
local notation "contactIn_" => Model.Contact w lo hi
local notation "bases_" => basesOf (SourceImage.A (Model.source w)) (SourceImage.B (Model.source w))


open EqualityIndex.Pivot.Shared.Incremental


variable {n : ℕ}

/-- Count level-linked nodes, one constant-size descriptor per suspended
or open window, and the previously accounted merger representation. -/
def Model.linkedSize (w : Model I d X) :=
  w.size+Fintype.card (FingerTree.Bulk.Address (w.table.data.size+1))+w.arc.main.slots.length

theorem Model.Valid.table_length (ok : w.Valid) :
    w.table.data.size≤I.left.length+I.right.length := by
  rw [w.table.size,ok.fixedSet,←ok.legal.side_canonical]
  cases d <;> simp [Inputs.side]

theorem Model.Valid.linked_size (ok : w.Valid) :
    w.linkedSize≤142*(1+I.left.length+I.right.length) := by
  have main := ok.size
  have extra := Pivot.Shared.Exact.linear w.table.data.size
  have limit := ok.table_length
  have slots := w.arc.main.slots_le
  have rows := ok.volume
  unfold ArchiveSpace.volume at rows
  unfold linkedSize
  omega

def linkedEndowment (csp : ℕ) := 6000*endowment csp+216000

theorem Model.Valid.linked_funds (ok : w.Valid) (held : w.Indexed n) (csp : ℕ) :
    w.linkedPhi csp n≤linkedEndowment csp*(I.left.length+I.right.length) := by
  have total := ok.volume
  unfold ArchiveSpace.volume at total
  have cap := book_bound w.arc.main held
  have funds := ok.funds csp
  rw [linkedPhi,linkedEndowment,Nat.add_mul,Nat.mul_assoc]
  omega

end Direct
end DCH.Merger.Physical.PaperReplace
