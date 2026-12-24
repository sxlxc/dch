module

public import DCH.Merger.Machine.ReplaceThreadStep

/-! The cost of the single list update fits in the phase allowance plus the column credit. A blank pass only changes the column credit. -/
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

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}
variable {edge : Fields} {tags : Point → EdgeNames}
variable {store : CutStore} {fixed : Point → EdgeNames} {sweep : Sweep} {N : Finset Shortcut}
variable {a : IndexedArchive u.table x.next N} {updated : CutStore} {g h : ReversePatch.Links.Store}

namespace Threaded

def rate (csp : ℕ) := 22368*(phaseAllowance csp+214*(7*(csp+3)))+8592+4114148
def peak (csp : ℕ) := 8412+22368*(1+phaseSpace csp)+8592+4114148

theorem pay {time before after prior next allowance n : ℕ}
    (rewritten : time+next≤prior+22368*allowance+8592*n+4114148)
    (paid : allowance+214*after≤214*before+phaseAllowance csp*(1+n)) :
    time+(next+22368*(214*after))≤prior+22368*(214*before)+rate csp*(1+n) := by
  rw [rate,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.add_mul]
  omega

theorem quiet {before after prior next n : ℕ}
    (same : next≤prior+8352*n)
    (paid : after≤before+7*(csp+3)*n) :
    next+22368*(214*after)≤prior+22368*(214*before)+rate csp*(1+n) := by
  have more := Nat.mul_le_mul_left (7*(csp+3)) (show n≤1+n by omega)
  unfold rate
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc 214]
  omega

theorem space {time prior next allowance n m : ℕ}
    (rewritten : time+next≤prior+22368*allowance+8592*n+4114148)
    (bill : allowance≤(1+phaseSpace csp)*(1+m+n))
    (credit : prior≤8412*m) : time≤peak csp*(1+m+n) := by
  rw [peak,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
  omega

end Threaded

end DCH.Merger.Physical.PaperReplace
