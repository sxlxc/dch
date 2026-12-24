module

public import DCH.Merger.Machine.ReplaceCreateForward

/-! Pay for the forward marker traversal with two extra copies of the existing archive charge. Both directional energies and both selection sets still enter symmetrically. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {edge : Fields} {tags : Point → EdgeNames}

def forwardPotential (I : Inputs) (d : Bool) (a b : Finset Point) (m n csp : ℕ) :=
  dualPotential I d a b m n csp slabScale+
    428*archivePotential (I.side (!d)).toFinset (I.side d).toFinset a b m n csp

theorem forwardPotential_swap (I : Inputs) (d : Bool) (a b : Finset Point) (m n csp : ℕ) :
    forwardPotential I d a b m n csp=forwardPotential I (!d) b a n m csp := by
  unfold forwardPotential
  rw [dualPotential_swap I d,Bool.not_not,archivePotential_swap]

def forwardFee (csp : ℕ) := 42334+428*(175+3*csp+11415+6*(csp+3))+2*(26*207+170*213)
def forwardConstant (csp : ℕ) := slabConstant csp+forwardFee csp
def forwardPeak (csp : ℕ) := slabPeak csp+42334

theorem charge_forward {n z m entry effort paid old new out csp : ℕ}
    (charge : entry+effort+207*m+213*z+214*new≤
      214*old+214*(phaseFee csp n+6*((csp+3)*n))+26*207+170*213)
    (cost : paid≤4764*n+306*z+42334) :
    paid+428*new≤428*old+forwardFee csp*(1+n+out) := by
  have mono := Nat.mul_le_mul_left (forwardFee csp) (show 1+n≤1+n+out by omega)
  apply le_trans _ (Nat.add_le_add_left mono _)
  unfold forwardFee
  unfold phaseFee at charge
  ring_nf at charge ⊢
  omega

def Slab.nextPotential (u : Slab I d) (csp : ℕ) :=
  forwardPotential I d u.whole.selected (u.rev.selections.image PointCertificate.origin)
    u.whole.energy u.rev.energy csp

def RepairTrace.nextPotential (r : RepairTrace x) (csp : ℕ) :=
  forwardPotential (J) d r.slice.forward.selected (r.slice.reverse.selections.image PointCertificate.origin)
    r.slice.forward.energy r.slice.reverse.energy csp

def RepairTrace.fwd (r : RepairTrace x) (edge : Fields) (tags : Point → EdgeNames) :
    CallResult (StreamState d × LinkResult) :=
  let plan := r.forwardCall edge tags
  ⟨(r.out.state,plan.ret),r.out.output,r.out.time+plan.time,r.out.peak+plan.time⟩

theorem RepairTrace.Checked.settle_forward (ok : r.Checked lo hi csp)
    (paid : r.out.time+r.potential csp≤u.potential csp+slabConstant csp*(1+L.length+r.out.output.length))
    (cost : (r.forwardCall edge tags).time≤4764*L.length+306*r.slice.edit.window.live.records.length+42334) :
    (r.fwd edge tags).time+r.nextPotential csp≤
      u.nextPotential csp+forwardConstant csp*(1+L.length+(r.fwd edge tags).output.length) := by
  have extra := charge_forward (out:=r.out.output.length) ok.bill.charge cost
  unfold RepairTrace.nextPotential Slab.nextPotential forwardPotential forwardConstant
  rw [fixedSide,Nat.add_mul]
  unfold RepairTrace.potential Slab.potential at paid
  dsimp only [RepairTrace.fwd]
  omega

theorem RepairTrace.Checked.scratch_forward (ok : r.Checked lo hi csp)
    (prior : r.out.peak≤s.heap.keys.card+slabPeak csp*(1+I.left.length+I.right.length+L.length))
    (cost : (r.forwardCall edge tags).time≤4764*L.length+306*r.slice.edit.window.live.records.length+42334) :
    (r.fwd edge tags).peak≤s.heap.keys.card+forwardPeak csp*(1+I.left.length+I.right.length+L.length) := by
  have size := ok.space
  unfold ArchiveSpace.volume at size
  have eq := congrArg (fun z => z.records.length) r.slice.edit.window.same
  simp only [Sites.append_records,List.length_append] at eq
  have bound := result_count I d p L
  unfold forwardPeak
  rw [Nat.add_mul]
  dsimp only [RepairTrace.fwd]
  omega

end DCH.Merger.Physical.PaperReplace
