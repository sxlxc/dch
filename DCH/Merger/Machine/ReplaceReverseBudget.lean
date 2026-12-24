module

public import DCH.Merger.Machine.ReplaceReverseStep

/-! Charge both directions of Create Shortcuts to the same phase and column potentials. The combined potential is invariant under exchanging the input sides. -/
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

def pairedPotential (I : Inputs) (d : Bool) (a b : Finset Point) (m n csp : ℕ) :=
  forwardPotential I d a b m n csp+
    (372800*214)*archivePotential (I.side (!d)).toFinset (I.side d).toFinset a b m n csp+
    46400*columnPotential (I.side (!d)).toFinset (I.side d).toFinset

theorem pairedPotential_swap (I : Inputs) (d : Bool) (a b : Finset Point) (m n csp : ℕ) :
    pairedPotential I d a b m n csp=pairedPotential I (!d) b a n m csp := by
  unfold pairedPotential
  rw [forwardPotential_swap I d,Bool.not_not,archivePotential_swap,columnPotential_swap]

def sweepFee (csp : ℕ) := 68568001+143200+
  372800*(214*(175+3*csp+11415+6*(csp+3))+26*207+170*213)
def pairedConstant (csp : ℕ) := forwardConstant csp+sweepFee csp
def pairedPeak (csp : ℕ) := forwardPeak csp+(372800*phaseSpace csp+46400*3+143200+68568001)

theorem charge_reverse {n z m entry effort paid old new out csp before_ after_ : ℕ}
    (charge : entry+effort+207*m+213*z+214*new≤
      214*old+214*(phaseFee csp n+6*((csp+3)*n))+26*207+170*213)
    (cost : paid+46400*after_≤372800*effort+46400*before_+143200*n+68568001) :
    paid+(372800*214)*new+46400*after_≤
      (372800*214)*old+46400*before_+sweepFee csp*(1+n+out) := by
  have mono := Nat.mul_le_mul_left (sweepFee csp) (show 1+n≤1+n+out by omega)
  apply le_trans _ (Nat.add_le_add_left mono _)
  unfold sweepFee
  unfold phaseFee at charge
  ring_nf at charge ⊢
  omega

def Slab.pairedPhi (u : Slab I d) (csp : ℕ) :=
  pairedPotential I d u.whole.selected (u.rev.selections.image PointCertificate.origin)
    u.whole.energy u.rev.energy csp

def RepairTrace.pairedPhi (r : RepairTrace x) (csp : ℕ) :=
  pairedPotential (J) d r.slice.forward.selected (r.slice.reverse.selections.image PointCertificate.origin)
    r.slice.forward.energy r.slice.reverse.energy csp

def RepairTrace.both (r : RepairTrace x) (edge : Fields) (tags : Point → EdgeNames)
    (store : CutStore) (fixed : Point → EdgeNames) (sweep : Sweep) :
    CallResult (StreamState d × LinkResult × (List CutPatch × Fields)) :=
  let front := r.fwd edge tags
  let back := x.sweepCall store fixed sweep
  ⟨(front.state.1,front.state.2,back.ret),front.output,front.time+back.time,front.peak+back.time⟩

theorem RepairTrace.ReverseStep.settle (step : r.ReverseStep store fixed sweep N)
    (ok : r.Checked lo hi csp)
    (paid : (r.fwd edge tags).time+r.nextPotential csp≤
      u.nextPotential csp+forwardConstant csp*(1+L.length+(r.fwd edge tags).output.length)) :
    let out := r.both edge tags store fixed sweep
    out.time+r.pairedPhi csp≤u.pairedPhi csp+pairedConstant csp*(1+L.length+out.output.length) := by
  have charge := charge_reverse (out:=(r.fwd edge tags).output.length) ok.bill.charge step.paid
  unfold RepairTrace.pairedPhi Slab.pairedPhi pairedPotential pairedConstant
  dsimp only [RepairTrace.both]
  rw [fixedSide,Nat.add_mul]
  unfold RepairTrace.nextPotential Slab.nextPotential at paid
  omega

theorem RepairTrace.ReverseStep.scratch (step : r.ReverseStep store fixed sweep N)
    (ok : r.Checked lo hi csp) (resident : u.Resident s)
    (peak : (r.fwd edge tags).peak≤
      s.heap.keys.card+forwardPeak csp*(1+I.left.length+I.right.length+L.length)) :
    (r.both edge tags store fixed sweep).peak≤
      s.heap.keys.card+pairedPeak csp*(1+I.left.length+I.right.length+L.length) := by
  let bound := 1+I.left.length+I.right.length+L.length
  obtain ⟨fr⟩ := ok.fringe
  have count := source_count I d
  have archive := (ArchiveSpace.linear u.whole u.rev fr.oldGP fr.oldDis fr.cuts fr.rev resident.inner csp).2
  have old := archive.trans (Nat.mul_le_mul_left _ (show (S).card+(V).card≤bound by unfold bound;omega))
  have charge := ok.bill.charge
  have effort : r.entry+r.effort≤phaseSpace csp*bound :=
    phase_space (n:=L.length) (by omega) old (by unfold bound;omega) (by unfold bound;omega)
  have col := columnPotential_le (S) (V)
  have cost := step.paid
  rw [pairedPeak,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 372800]
  dsimp only [RepairTrace.both]
  unfold bound at effort
  omega

end DCH.Merger.Physical.PaperReplace
