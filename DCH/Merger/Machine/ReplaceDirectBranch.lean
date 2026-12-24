module

public import DCH.Merger.Machine.ReplaceDirectQuiet

import Mathlib.Tactic

/-! The two causes of an interior replacement. The decoder's return value distinguishes the traces. All admissible traces meet the same bound. -/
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

variable {out : CallResult (Model (I.replace d p L) d X)}

def branchRate (csp : ℕ) := max (rate csp) (quietRate csp)

theorem Post.weaken {a b : ℕ} (h : Post w p L reuse csp out a) (le : a≤b) :
    Post w p L reuse csp out b := by
  refine ⟨h.valid,h.read,h.report,h.preserved,h.events,h.bases,h.bill.trans ?_,h.scratch.trans ?_,h.size⟩
  · gcongr
  · unfold scratchRate
    gcongr

def Branch (w : Model I d X) (p : Point) (L : List Point) (handle : ℕ)
    (lo hi : Point) (reuse : Point → Option ℕ) (csp : ℕ)
    (out : CallResult (Model (I.replace d p L) d X)) : Prop :=
  ContactCall I d p L handle lo hi reuse csp w out ∨ QuietCall I d p L handle lo hi reuse csp w out

theorem Branch.correct (run : Branch w p L (w.loc p) lo hi reuse csp out)
    (ok : w.Valid) (legal : changes_) (gp : GeneralPosition I.points)
    (gp' : GeneralPosition (J).points) (ex : exclusive I) (ex' : exclusive (J)) :
    Post w p L reuse csp out (branchRate csp) := by
  rcases run with action|action
  · cases action with
    | run t steps phase cuts => exact (t.post ok steps phase cuts).weaken (le_max_left ..)
  · cases action with
    | run q steps source frame =>
      exact (q.post ok source steps frame legal gp gp' ex ex').weaken (le_max_right ..)

theorem Model.Valid.branch (ok : w.Valid)
    (legal : changes_) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (inside : editIn_) (large : 125≤csp)
    (policy : ∀q∈L,∀i,reuse q=some i → (bases_).owns I q i) :
    ∃out,Branch w p L (w.loc p) lo hi reuse csp out := by
  by_cases hit : w.Contact lo hi
  · obtain ⟨out,run,_⟩ := ok.replace_contact legal gone gp gp' ex ex' inside hit large policy
    exact ⟨out,.inl run⟩
  · obtain ⟨out,run,_⟩ := ok.replace_quiet legal gone gp gp' ex ex' inside hit csp policy
    exact ⟨out,.inr run⟩

end Direct

end DCH.Merger.Physical.PaperReplace
