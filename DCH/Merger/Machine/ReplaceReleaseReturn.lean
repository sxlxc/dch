module

public import DCH.Merger.Machine.ReplaceReleaseBudget

/-! Postcondition for the single measured edit, including all four live-space and workspace statements. -/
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

def rate (csp : ℕ) := Cabinet.stepRate csp+cleanRate csp
def extraPeak (csp : ℕ) := Cabinet.stepPeak csp+cleanPeak csp

structure Return (w : Depot I d X) (L : List Point) (csp : ℕ) {Y : Inputs}
    (ret : CallResult (Depot Y d X)) : Prop where
  valid : ret.state.Valid
  read : ret.state.loc.Valid Y
  report : ret.output=(I.report Y).map ret.state.loc.locate
  preserved : ∀q∈I.points,q∈Y.points → ret.state.loc.locate q=w.loc.locate q
  work : ret.time+ret.state.phi csp≤w.phi csp+rate csp*(1+L.length+ret.output.length)
  peak : ret.peak≤w.space+extraPeak csp*(1+I.left.length+I.right.length+L.length)
  live : ret.state.space≤22*(1+Y.left.length+Y.right.length)
  volume : ret.state.cabinet.arc.volume≤12*(Y.left.length+Y.right.length)

theorem finish (ret : Cabinet.Post w.cabinet L csp out)
    (allow : Allow w.cabinet w.fields L csp out.state out.output.length lost issued)
    (gp : GeneralPosition Y.points) (ex : exclusive Y) :
    Return w L csp (finalResult out w.fields lost issued) := by
  have valid := allow.closed.1
  refine ⟨valid,valid.valid.valid_locators,ret.report,ret.preserved,?_,?_,
    valid.fit.linear valid.valid gp ex,ret.volume⟩
  · have old := ret.work
    have fee := allow.cost
    change out.time+(clean out.state.image.heap w.fields lost issued).time+
      (out.state.phi csp+214*out.state.arc.reserve csp)≤
      w.cabinet.phi csp+214*w.cabinet.arc.reserve csp+rate csp*(1+L.length+out.output.length)
    rw [rate,Nat.add_mul]
    omega
  · have old := ret.peak
    have fee := allow.peak
    change out.peak+(clean out.state.image.heap w.fields lost issued).time≤
      w.cabinet.image.heap.keys.card+extraPeak csp*(1+I.left.length+I.right.length+L.length)
    rw [extraPeak,Nat.add_mul]
    omega

theorem Return.linear {ret : CallResult (Depot Y d X)}
    (prev : w.Valid) (gp : GeneralPosition I.points) (ex : exclusive I) (after_ : Return w L csp ret) :
    ret.peak≤(22+extraPeak csp)*(1+I.left.length+I.right.length+L.length) := by
  have live : w.space≤22*(1+I.left.length+I.right.length) := prev.fit.linear prev.valid gp ex
  rw [Nat.add_mul]
  have := after_.peak
  omega

end Reclaim

end DCH.Merger.Physical.PaperReplace
