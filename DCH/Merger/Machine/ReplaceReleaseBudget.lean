module

public import DCH.Merger.Machine.ReplaceReleaseExec

/-! Reuse the existing phase allowance to charge the traversals, saved links and releases under a single augmented potential. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {X : Finset Point}


namespace Reclaim
variable {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}
  {index : FieldsAt} {tr : Cabinet.Trace f₀ p L} {silent : Cabinet.BlankTrace f₀ p L lo hi}
  {lost : List Row} {issued : List Bundle}

variable {w : Depot I d X} {Y : Inputs} {out : CallResult (Cabinet Y d X)}

def cleanRate (csp : ℕ) := phaseAllowance csp+214*(7*(csp+3))+4
def cleanPeak (csp : ℕ) := phaseSpace csp+5

structure Allow (f : Cabinet I d X) (index : FieldsAt) (L : List Point) (csp : ℕ)
    {Y : Inputs} (next : Cabinet Y d X) (reported : ℕ) (lost : List Row) (issued : List Bundle) : Prop where
  closed : Closed next index lost issued
  cost : (clean next.image.heap index lost issued).time+214*next.arc.reserve csp≤
    214*f.arc.reserve csp+cleanRate csp*(1+L.length+reported)
  peak : (clean next.image.heap index lost issued).time≤
    cleanPeak csp*(1+I.left.length+I.right.length+L.length)

theorem empty_budget {next : Cabinet Y d X} {reported}
    (done_ : Closed next index [] [])
    (credit : next.arc.reserve csp≤f.arc.reserve csp+7*(csp+3)*L.length) :
    Allow f index L csp next reported [] [] := by
  have time : (clean next.image.heap index [] []).time=4 := rfl
  refine ⟨done_,?_,?_⟩
  · have bill := Nat.mul_le_mul_left 214 credit
    have amount := Nat.mul_le_mul_left (214*(7*(csp+3))) (show L.length≤1+L.length+reported by omega)
    rw [Nat.mul_add,←Nat.mul_assoc] at bill
    rw [cleanRate,Nat.add_mul,Nat.add_mul]
    omega
  · rw [cleanPeak,Nat.add_mul]
    omega

theorem contact_budget (run : tr.Runs handle lo hi reuse csp)
    (done_ : Closed tr.result.state index lost issued)
    (fee : (clean tr.after_.heap index lost issued).time≤tr.repair.allowance+3) :
    Allow f₀ index L csp tr.result.state tr.result.output.length lost issued := by
  have bill := run.forward.checked.allowance_cost run.joined tr.result.output.length
  change tr.repair.allowance+214*tr.arc.reserve csp≤214*f₀.arc.reserve csp+
    phaseAllowance csp*(1+L.length+tr.result.output.length) at bill
  have space := run.forward.checked.allowance_space run.source
  refine ⟨done_,?_,?_⟩
  · change (clean tr.after_.heap index lost issued).time+214*tr.arc.reserve csp≤
      214*f₀.arc.reserve csp+cleanRate csp*(1+L.length+tr.result.output.length)
    rw [cleanRate,Nat.add_mul,Nat.add_mul]
    omega
  · change (clean tr.after_.heap index lost issued).time≤_
    rw [cleanPeak,Nat.add_mul]
    rw [Nat.add_mul,Nat.one_mul] at space
    omega

end Reclaim

end DCH.Merger.Physical.PaperReplace
