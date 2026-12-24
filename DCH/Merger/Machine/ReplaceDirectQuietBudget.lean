module

public import DCH.Merger.Machine.ReplaceDirectQuietReady

import Mathlib.Tactic

/-! When the slot count is unchanged only the columns, archive and public bridge can increase the potential. Pay for them from the supplied vertices. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {csp handle : ℕ} {slice : RepairSlice x}

variable {cells_ : StorageView} {guide : Stations.Guide}
local notation "rep_" => Presented s u cells_ guide
local notation "hit_" => InteriorEdit I d p lo hi (Slab.G u) (Slab.low u) (Slab.high u)
local notation "contact_" => SourceFace.Covered V (Slab.G u) (Prod.fst lo) (Prod.fst hi)

open ClipAccess
variable {edge : Fields} {ports front : SourceFace.Slots}
local notation "BlankAt" => SourceFace.Blank (SplicePost.view (Opened.post x)) V T (Slab.G u) (Slab.ranges u) lo hi
local notation "entry_" => Open x handle lo hi reuse
local notation "Back" edit:max => Opposite (K:=Slab.K u) (Opened.next x)
  (Sites.bands (SourceFace.Blank.sites edit (Slab.whole u)))
local notation "origSel_" => Sites.selected (Slab.whole u) ∪
  Finset.image PointCertificate.origin (Opposite.selections (Slab.rev u))

variable {res : CallResult (BlankState d)} {img : SourceImage (I.replace d p L)}
local notation "public_" => Preserved (Opened.post x) (Opened.v x) (Opened.room x) (SourceImage.dir s)
  (SourceImage.addr s) (publicAt (SourceImage.addr s)) (SourceImage.heap img)
  (SourceImage.es img) (SourceImage.addr img)
local notation "publicFee_" => repairPotential (J) (origSel_) csp
local notation "oldFee_" => repairPotential I (origSel_) csp

def weight (scale σ bridge archive col slots : ℕ) :=
  4*(bridge+(scale+1)*(214*archive)+58*col+40*(5*slots+2784*col))+
    (1700*46400*col+(σ+1)*(214*archive))

def quietRate (csp : ℕ) :=
  weight (directScale prepareScale) installScale
    (openScale+Caller.allowance R F+clearHeads.cost+1+repairConstant csp) (7*(csp+3)) 3 0+819

theorem quiet_charge {scale σ time more old new a b i j per extra n slots : ℕ}
    (cover : time+new≤old+per*n) (arc : b≤a+extra*n) (cols : j≤ i+3*n)
    (limit : more+128≤819*n) :
    time+more+128+weight scale σ new b j slots≤
      weight scale σ old a i slots+(weight scale σ per extra 3 0+819)*n := by
  have l : time+more+128+weight scale σ new b j slots≤
      weight scale σ (time+new) b j slots+819*n := by unfold weight;omega
  refine l.trans (le_trans ?_ (le_of_eq (show
      weight scale σ (old+per*n) (a+extra*n) (i+3*n) slots+819*n=_
    from by unfold weight;ring)))
  unfold weight
  gcongr

def quietPotential (edit : BlankAt) (back : Back edit) (csp : ℕ) :=
  balance (J) d (edit.sites u.whole).selected (back.selections.image PointCertificate.origin)
    (edit.sites u.whole).energy back.energy csp (Spine.credit (edit.sites u.whole) back)

theorem QuietFrame.paid (after_ : QuietFrame x img res csp)
    (legal : LegalReplace I d p L) {edit : BlankAt} {back : Back edit}
    (renew : edit.SameBack u.rev back) {extra : ℕ} (limit : extra≤33*L.length+691) :
    res.time+extra+128+quietPotential edit back csp≤ initial u csp+
      quietRate csp*(1+L.length+res.output.length) := by
  have direct := blank_entry_charge after_.cost
  have same := ReversePatch.same renew.searches
  unfold quietPotential initial balance directPotential dualPotential replacementPotential reserve
  simp only [Spine.credit,ReversePatch.count,ReversePatch.held,
    edit.origins,edit.energy,renew.origins,renew.energy,edit.slots,same,fixed_source]
  apply quiet_charge (scale:=directScale prepareScale) (σ:=installScale) direct
    (extra:=7*(csp+3)) (slots:=ReversePatch.count u.whole u.rev)
  · have prev := x.blank_cert legal u.whole.selected
      (u.rev.selections.image PointCertificate.origin) csp
    have more := Nat.mul_le_mul_left (csp+3) (show L.length≤1+L.length+res.output.length by omega)
    unfold archivePotential
    rw [Nat.mul_assoc 7]
    omega
  · have prev := x.blank_cert legal ∅ ∅ 0
    unfold columnPotential
    omega
  · omega

end Direct

end DCH.Merger.Physical.PaperReplace
