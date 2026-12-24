module

public import DCH.Merger.Machine.ReplaceBlankArchive

/-! Charge a blank call to precisely the potential used by the two-phase branch. No change in either stored search energy is required. -/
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

def chargeWeight (scale σ repair archive columns : ℕ) :=
  5*(8*(8*(105*(repair+(scale+1)*(214*archive)+58*columns+428*archive+
    (372800*214)*archive+46400*columns))+σ*(214*archive)))

def blankRate (csp : ℕ) :=
  chargeWeight slabScale stationScale (openScale+Caller.allowance R F+clearHeads.cost+1+repairConstant csp)
    (7*(csp+3)) 3

theorem chargeWeight_mono {scale σ effort next cost b b' a a' c c' n : ℕ}
    (fee : effort+b'≤b+cost*n) (archive : a'≤a+next*n) (columns : c'≤c+3*n) :
    effort+chargeWeight scale σ b' a' c'≤
      chargeWeight scale σ b a c+chargeWeight scale σ cost next 3*n := by
  have left : effort+chargeWeight scale σ b' a' c'≤chargeWeight scale σ (effort+b') a' c' := by
    unfold chargeWeight
    simp only [Nat.add_assoc]
    omega
  refine left.trans (le_trans ?_ (le_of_eq (show chargeWeight scale σ (b+cost*n) (a+next*n) (c+3*n)=_
    from by unfold chargeWeight;ring)))
  unfold chargeWeight
  gcongr

theorem Opened.blank_cert (x : Opened s u p L)
    (legal : LegalReplace I d p L) (sel back : Finset Point) (csp : ℕ) :
    certificatePotential S T sel back csp≤certificatePotential S V sel back csp+(csp+3)*L.length := by
  have a := settle S T V sel sel csp 0 0 legal.shrinking (fun _ _ h _ => h)
  have b := @settle_edited S V T x.post.view x.post.valid legal.shrinking back back ∅ csp (fun _ _ h _ => h)
  rw [x.post.fresh] at b
  unfold certificatePotential
  omega

end DCH.Merger.Physical.PaperReplace
