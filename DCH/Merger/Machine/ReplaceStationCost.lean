module

public import DCH.Merger.Machine.ReplacePhaseAllowance

/-! Add the actual station writer to the time and peak totals. All fields in the returned station line belong to the same execution as the reported locators. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts
open ReverseJobs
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

open ClipAccess
variable {img : SourceImage (I.replace d p L)} {newTags newFixed : Point → EdgeNames}

variable {a : IndexedArchive u.table x.next N} {updated : CutStore} {initial : Point → EdgeNames}

variable {ports : SourceFace.Slots}

variable {X : Finset Point} {table : CandidateTable X} {other : CandidateTable (I.side d).toFinset}
  {K : Finset Shortcut} {start : ℕ} {selected : Point → ℕ}
  {sta : EdgeTape (UpperChain X) EdgeLabels} {archive : IndexedArchive table other K}

open Stations
variable {book : StationStore} {idx : Seeds}
local notation "oldNames" => Stations.directory d u.selected u.owners u.faces
local notation "nextNames" => Stations.directory d u.selected a.owners a.faces

def appendWork {α β : Type} (before : CallResult α) (step : TimeM ℕ β) : CallResult (α × β) :=
  ⟨(before.state,step.ret),before.output,before.time+step.time,before.peak+step.time⟩

variable {α : Type} {call : TimeM ℕ α} {scale : ℕ}

theorem RepairTrace.Checked.indexed_cost (ok : r.Checked lo hi csp)
    (resident : u.Resident s) (link : r.BothConnected edge tags store fixed sweep a updated)
    (bill : call.time≤scale*r.allowance)
    (paid : (r.withPorts edge tags store fixed sweep ports).time+a.portPhi (J) d csp≤
      (u.archive edge).portPhi I d csp+
        portConstant csp*(1+L.length+(r.withPorts edge tags store fixed sweep ports).output.length))
    (space : (r.withPorts edge tags store fixed sweep ports).peak≤
      s.heap.keys.card+portPeak csp*(1+I.left.length+I.right.length+L.length)) :
    let out := appendWork (r.withPorts edge tags store fixed sweep ports) call
    out.time+a.indexedPhi (J) d scale csp≤
      (u.archive edge).indexedPhi I d scale csp+indexedFee scale csp*(1+L.length+out.output.length) ∧
    out.peak≤s.heap.keys.card+indexedPeak scale csp*(1+I.left.length+I.right.length+L.length) := by
  have settled := phase_charge (scale:=scale) paid
    (ok.allowance_cost link (r.withPorts edge tags store fixed sweep ports).output.length)
  have cap := Nat.mul_le_mul_left scale (ok.allowance_space resident)
  unfold appendWork IndexedArchive.indexedPhi indexedFee indexedPeak
  rw [Nat.add_mul (portPeak csp),Nat.mul_assoc scale]
  constructor <;> dsimp only <;> omega

def stationScale := 2112

theorem RepairTrace.station_charge
    (bill : call.time≤12*r.effort+192*r.slice.edit.window.live.records.length+2112) :
    call.time≤stationScale*r.allowance := by
  unfold stationScale allowance
  omega

end DCH.Merger.Physical.PaperReplace
