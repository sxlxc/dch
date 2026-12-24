module

public import DCH.Merger.Machine.ReplaceDirectLocator
public import DCH.Merger.Machine.ReplaceTableSpace

import Mathlib.Tactic

/-! Linear resident space including both clipped chains, their cut extents and the two directional indexes. Count the archive once and both orientations of the shared slots. -/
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

namespace Model
local notation "n_" => I.left.length+I.right.length

def clipped (w : Model I d X) :=
  (UpperChain (discretize V w.G)).length+(UpperChain (discretize X w.K)).length

/-- Twelve source positions per input cover candidate and column data,
contact and start links. A shared slot holds a link, a public marker,
two edge labels and a side field. Each clipped vertex has a label, a
pin and two lost-event fields. -/
def size (w : Model I d X) :=
  w.source.heap.keys.card+ArchiveSpace.volume w.arc.main w.arc.rev+
    5*ReversePatch.count w.arc.main w.arc.rev+4*w.clipped+
    2*(w.moving.store.ranges.length+w.fixed.store.ranges.length)+12*(n_)+16

theorem Valid.legal (ok : w.Valid) : I.Legal := by
  obtain ⟨_,t⟩ := ok.bridge.ready
  exact t.legal

theorem Valid.volume (ok : w.Valid) :
    ArchiveSpace.volume w.arc.main w.arc.rev≤12*(n_) :=
  (ok.ready.space 125).1.trans (Nat.mul_le_mul_left _ (by rw [ok.fixedSet];exact source_count I d))

theorem Valid.size (ok : w.Valid) : w.size≤128*(1+I.left.length+I.right.length) := by
  have guard := ok.moving.guard
  have back := ok.fixed.guard
  have left := Switch.extent_count guard.2.1 guard.1
  have right := Switch.extent_count back.2.1 back.1
  have both : w.moving.store.ranges.length+w.fixed.store.ranges.length≤(n_) := by
    have len := Nat.add_le_add left right
    apply len.trans
    rw [ok.fixedSet,←ok.legal.side_canonical,←ok.legal.side_canonical]
    cases d <;> simp [Inputs.side,Nat.add_comm]
  have raw : X.card+(V).card≤(n_) := by rw [ok.fixedSet];exact source_count I d
  have l := Threaded.clipped_bound guard.2.1
  have r := Threaded.clipped_bound back.2.1
  have vol := ok.volume
  have slots := ReversePatch.count_le w.arc.main w.arc.rev
  have public_ := ok.bounded.trans (footprint_linear I)
  unfold Model.size clipped
  omega

end Model

end Direct

end DCH.Merger.Physical.PaperReplace
