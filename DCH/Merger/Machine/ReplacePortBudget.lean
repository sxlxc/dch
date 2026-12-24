module

public import DCH.Merger.Machine.ReplacePortState

/-! Charge port writes on the same execution as the clipped chain reconstruction. The port fields reside on their source shells. -/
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

def portConstant (csp : ℕ) := 8*tapeConstant csp
def portPeak (csp : ℕ) := 8*tapePeak csp

def IndexedArchive.portPhi {X Y : Finset Point} {table : CandidateTable X} {other : CandidateTable Y}
    {K : Finset Shortcut} (I : Inputs) (d : Bool) (a : IndexedArchive table other K) (csp : ℕ) :=
  8*a.tapePhi I d csp

def RepairTrace.withPorts (r : RepairTrace x) (edge : Fields) (tags : Point → EdgeNames)
    (store : CutStore) (fixed : Point → EdgeNames) (sweep : Sweep) (ports : SourceFace.Slots) :=
  let before := r.threaded edge tags store fixed sweep
  let change := x.backPorts store fixed sweep ports
  CallResult.mk (before.state,change.ret) before.output (before.time+change.time) (before.peak+change.time)

theorem RepairTrace.port_cost
    (cost : (x.backPorts store fixed sweep ports).time≤7*(x.backDraw store fixed sweep).time)
    (paid : (r.threaded edge tags store fixed sweep).time+a.tapePhi (J) d csp≤
      (u.archive edge).tapePhi I d csp+tapeConstant csp*(1+L.length+(r.threaded edge tags store fixed sweep).output.length))
    (space : (r.threaded edge tags store fixed sweep).peak≤
      s.heap.keys.card+tapePeak csp*(1+I.left.length+I.right.length+L.length)) :
    let out := r.withPorts edge tags store fixed sweep ports
    out.time+a.portPhi (J) d csp≤(u.archive edge).portPhi I d csp+portConstant csp*(1+L.length+out.output.length) ∧
    out.peak≤s.heap.keys.card+portPeak csp*(1+I.left.length+I.right.length+L.length) := by
  have first : s.heap.keys.card≤r.out.peak := by
    change _≤r.prefix+max (openPeak s.heap L.length) r.res.peak
    unfold openPeak
    omega
  unfold portConstant portPeak IndexedArchive.portPhi
  simp only [withPorts,threaded,both,fwd,Nat.mul_assoc] at paid space ⊢
  omega

end DCH.Merger.Physical.PaperReplace
