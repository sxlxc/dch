module

public import DCH.Merger.Machine.ReplaceTapeState

/-! Account for both labelled streams in the actual replacement. Rescaling the symmetric archive potential pays for the extra constant work per shortcut step. The initial source heap is counted only once. -/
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

def tapeConstant (csp : ℕ) := 105*pairedConstant csp
def tapePeak (csp : ℕ) := 105*pairedPeak csp

def IndexedArchive.tapePhi {X Y : Finset Point} {table : CandidateTable X} {other : CandidateTable Y}
    {K : Finset Shortcut} (I : Inputs) (d : Bool) (a : IndexedArchive table other K) (csp : ℕ) :=
  105*a.paired I d csp

def RepairTrace.threaded (r : RepairTrace x) (edge : Fields) (tags : Point → EdgeNames)
    (store : CutStore) (fixed : Point → EdgeNames) (sweep : Sweep) :
    CallResult (StreamState d × LinkResult × (List CutPatch × Fields) × Strip × List Strip) :=
  let pair := r.both edge tags store fixed sweep
  let front := r.frontDraw edge tags
  let back := x.backDraw store fixed sweep
  ⟨(pair.state.1,pair.state.2.1,pair.state.2.2,front.ret,back.ret),pair.output,
    pair.time+front.time+back.time,pair.peak+front.time+back.time⟩

theorem RepairTrace.threaded_cost
    (forward : (r.frontDraw edge tags).time≤104*(r.forwardCall edge tags).time)
    (reverse : (x.backDraw store fixed sweep).time≤104*(x.sweepCall store fixed sweep).time)
    (paid : (r.both edge tags store fixed sweep).time+a.paired (J) d csp≤
      (u.archive edge).paired I d csp+pairedConstant csp*(1+L.length+(r.both edge tags store fixed sweep).output.length))
    (space : (r.both edge tags store fixed sweep).peak≤
      s.heap.keys.card+pairedPeak csp*(1+I.left.length+I.right.length+L.length)) :
    let out := r.threaded edge tags store fixed sweep
    out.time+a.tapePhi (J) d csp≤(u.archive edge).tapePhi I d csp+tapeConstant csp*(1+L.length+out.output.length) ∧
    out.peak≤s.heap.keys.card+tapePeak csp*(1+I.left.length+I.right.length+L.length) := by
  have first : s.heap.keys.card≤r.out.peak := by
    change _≤r.prefix+max (openPeak s.heap L.length) r.res.peak
    unfold openPeak
    omega
  unfold tapeConstant tapePeak IndexedArchive.tapePhi
  simp only [threaded,both,fwd,Nat.mul_assoc] at paid space ⊢
  omega

end DCH.Merger.Physical.PaperReplace
