module

public import DCH.Merger.Machine.ReplaceBlankCharge

/-! Expand the existing potential into its bridge, archive and column terms and pay for the bridge execution under this same potential. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs ClipAccess Stations
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {edge : Fields} {ports front : SourceFace.Slots}
local notation "BlankAt" => SourceFace.Blank (SplicePost.view (Opened.post x)) V T (Slab.G u) (Slab.ranges u) lo hi

variable {store : CutStore} {fixed tags : Point → EdgeNames} {idx : Seeds} {data : GuideFields}
  {img : SourceImage (I.replace d p L)}
local notation "before_" => IndexedArchive.Guarded (d:=d) (Slab.archive u edge) store s (Slab.start u)
  (Slab.selected u) tags fixed ports front (Slab.sta u) idx (Slab.book u) data
local notation "Back" edit:max => Opposite (K:=Slab.K u) (Opened.next x)
  (Sites.bands (SourceFace.Blank.sites edit (Slab.whole u)))
local notation "Home" edit:max => Housed img d (SourceFace.Blank.sites edit (Slab.whole u))
  (Slab.start u) (Slab.rows u) (Slab.selected u) (Slab.owners u) (Slab.faces u)

variable {X : Finset Point} {table : CandidateTable X} {other : CandidateTable (I.side d).toFinset}
  {K : Finset Shortcut}

theorem IndexedArchive.guard_balance (a : IndexedArchive table other K) (csp : ℕ) (source : X=S) :
    a.guardPhi I d csp=chargeWeight slabScale stationScale
      (repairPotential I (a.forward.selected∪a.reverse.selections.image PointCertificate.origin) csp)
      (archivePotential S V a.forward.selected (a.reverse.selections.image PointCertificate.origin)
        a.forward.energy a.reverse.energy csp) (columnPotential S V) := by
  subst X
  rfl

theorem blank_entry_charge {effort extra result n : ℕ}
    (paid : effort+extra≤blankWork d n+result+repairConstant csp*(1+n+handle)) :
    effort+extra≤result+(openScale+Caller.allowance R F+clearHeads.cost+1+repairConstant csp)*(1+n+handle) := by
  have fee := (open_time d n).trans (Nat.mul_le_mul_left openScale (Nat.le_add_right (1+n) handle))
  have one := Nat.mul_le_mul_left (Caller.allowance R F+clearHeads.cost+1)
    (show 1≤1+n+handle by omega)
  rw [Nat.mul_one,Nat.add_mul,Nat.add_mul] at one
  unfold blankWork at paid
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  omega

local notation "sel" => Sites.selected (Slab.whole u) ∪
  Finset.image PointCertificate.origin (Opposite.selections (Slab.rev u))

theorem Opened.blank_bill (edit : BlankAt) (edge : Fields)
    (legal : LegalReplace I d p L) {back : Back edit} (renew : edit.SameBack u.rev back)
    {res : CallResult (BlankState d)}
    (paid : res.time+repairPotential (J) (sel) csp≤blankWork d L.length+repairPotential I (sel) csp+
      repairConstant csp*(1+L.length+res.output.length)) :
    res.time+(x.blankArchive edge edit back).guardPhi (J) d csp≤
      (u.archive edge).guardPhi I d csp+blankRate csp*(1+L.length+res.output.length) := by
  rw [IndexedArchive.guard_balance _ _ (fixed_source I d p L).symm,
    IndexedArchive.guard_balance _ _ rfl]
  simp only [blankArchive,Slab.archive,edit.origins,edit.energy,renew.origins,renew.energy,fixed_source]
  have length : L.length≤1+L.length+res.output.length := by omega
  apply chargeWeight_mono (blank_entry_charge paid)
  · have credit := x.blank_cert legal u.whole.selected
      (u.rev.selections.image PointCertificate.origin) csp
    have more := Nat.mul_le_mul_left (csp+3) length
    unfold archivePotential
    rw [Nat.mul_assoc]
    omega
  · have credit := x.blank_cert legal ∅ ∅ 0
    unfold columnPotential
    omega

end DCH.Merger.Physical.PaperReplace
