module

public import DCH.Merger.Machine.ReplaceDispatch

/-! Account for dispatch, packet construction, execution and return in the same amortized inequality. -/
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

namespace Cabinet
variable {f : Cabinet I d X}

variable {Y : Inputs} {out : CallResult (Cabinet (I.replace d p L) d X)}

def stepRate (csp : ℕ) := interiorConstant csp+15
def stepPeak (csp : ℕ) := interiorPeak csp+15

structure Post (f : Cabinet I d X) (L : List Point) (csp : ℕ) {Y : Inputs}
    (out : CallResult (Cabinet Y d X)) : Prop where
  valid : out.state.Valid
  read : out.state.locators.Valid Y
  report : out.output=(I.report Y).map out.state.locateAt
  preserved : ∀q∈I.points,q∈Y.points → out.state.locateAt q=f.locateAt q
  work : out.time+out.state.phi csp≤f.phi csp+stepRate csp*(1+L.length+out.output.length)
  peak : out.peak≤f.image.heap.keys.card+stepPeak csp*(1+I.left.length+I.right.length+L.length)
  volume : out.state.arc.volume≤12*(Y.left.length+Y.right.length)

theorem Valid.keep_post (ok : f.Valid) (gp : GeneralPosition I.points) (ex : exclusive I)
    (handle : ℕ) (L : List Point) (csp : ℕ) :
    Post f L csp (f.keepResult handle L) := by
  refine ⟨ok,ok.valid_locators,by rw [Retained.no_report];rfl,fun _ _ _ => rfl,?_,?_,ok.volume gp ex⟩
  · have fee := test_cost f handle L
    simp only [keepResult,stepRate,Nat.add_mul,List.length_nil]
    omega
  · exact Nat.le_add_right _ _

theorem Finished.install (ret : Finished f p L csp out)
    (handle : ℕ) (reuse : Point→Option ℕ) : Post f L csp (f.installed handle L reuse out) := by
  have read := test_cost f handle L
  have packet := (Metered.entry_spec f.image.heap d handle L reuse).2
  refine ⟨ret.valid,ret.read,ret.report,ret.preserved,?_,?_,ret.volume⟩
  · have cost := ret.work
    simp only [installed,stepRate,Nat.add_mul]
    omega
  · have space := ret.peak
    simp only [installed,stepPeak,Nat.add_mul]
    omega

end Cabinet

end DCH.Merger.Physical.PaperReplace
