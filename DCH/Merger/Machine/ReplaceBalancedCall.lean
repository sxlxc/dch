module

public import DCH.Merger.Machine.ReplacePublishedCall
public import DCH.Merger.Machine.ReplaceSelectionBudget

/-! One potential pays for publication, the two certificate phases,
ray walks and bridge searches. Its value is independent of which
input is about to be edited. The scale converts primitive phase
steps and site emission to instruction costs. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality
open scoped Classical


def replacementPotential (I : Inputs) (d : Bool) (fixedSel editedSel : Finset Point)
    (forward backward csp scale : ℕ) :=
  repairPotential I (fixedSel∪editedSel) csp+
    (scale+1)*(214*archivePotential (I.side (!d)).toFinset (I.side d).toFinset
      fixedSel editedSel forward backward csp)

theorem replacementPotential_swap (I : Inputs) (d : Bool) (a b : Finset Point)
    (x y csp scale : ℕ) :
    replacementPotential I d a b x y csp scale=replacementPotential I (!d) b a y x csp scale := by
  unfold replacementPotential
  rw [Bool.not_not,Finset.union_comm,archivePotential_swap]

def phaseFee (csp n : ℕ) := (175+3*csp)*n+11415

def replacementConstant (csp scale : ℕ) :=
  repairConstant csp+(1+headCost+126)+scale+
    (scale+1)*(214*(175+3*csp+11415+6*(csp+3))+(26*207+170*213))

/-- The second summand counts one pass of each site for emission
and retirement in the prefix, in addition to the measured publication
costs 206 and 212. The scale may also account for additional passes. -/
def prefixVolume (entry phaseWork m z n : ℕ) := entry+phaseWork+m+z+(1+n)

theorem settle_publication {entry phaseWork m z n output work time csp scale oldA newA oldB newB : ℕ}
    (charge : entry+phaseWork+207*m+213*z+214*newA ≤
      214*oldA+214*(phaseFee csp n+6*((csp+3)*n))+26*207+170*213)
    (effort : work≤scale*prefixVolume entry phaseWork m z n)
    (actual : time+newB≤work+1+(headCost+finishCost m z)+oldB+repairConstant csp*(1+n+output)) :
    time+(newB+(scale+1)*(214*newA))≤
      oldB+(scale+1)*(214*oldA)+replacementConstant csp scale*(1+n+output) := by
  let vol := 1+n+output
  let cost := 214*(175+3*csp+11415+6*(csp+3))+(26*207+170*213)
  have basic : 214*(phaseFee csp n+6*((csp+3)*n))+26*207+170*213≤cost*vol := by
    have hn : n≤vol := by unfold vol;omega
    have hv : 1≤vol := by unfold vol;omega
    have h := Nat.mul_le_mul_left csp hn
    unfold cost phaseFee
    simp only [Nat.add_mul,Nat.mul_assoc]
    omega
  let passes := entry+phaseWork+207*m+213*z
  have before : passes+214*newA≤214*oldA+cost*vol := by unfold passes;omega
  have scaled := Nat.mul_le_mul_left (scale+1) before
  have small : work+206*m+212*z≤(scale+1)*passes+scale*vol := by
    have mono : prefixVolume entry phaseWork m z n≤passes+vol := by unfold prefixVolume passes vol;omega
    have h := effort.trans (Nat.mul_le_mul_left scale mono)
    rw [Nat.mul_add] at h
    rw [Nat.add_mul,Nat.one_mul]
    unfold passes at *
    omega
  have start : 1+headCost+126≤(1+headCost+126)*vol := Nat.le_mul_of_pos_right _ (by unfold vol;omega)
  change time+newB≤work+1+(headCost+(206*m+212*z+126))+oldB+repairConstant csp*vol at actual
  change _≤oldB+(scale+1)*(214*oldA)+(repairConstant csp+(1+headCost+126)+scale+(scale+1)*cost)*vol
  rw [Nat.add_mul _ ((scale+1)*cost),Nat.add_mul _ scale,Nat.add_mul _ (1+headCost+126),
    Nat.mul_assoc (scale+1) cost]
  rw [Nat.mul_add _ passes,Nat.mul_add _ (214*oldA)] at scaled
  omega

end DCH.Merger.Physical.PaperReplace
