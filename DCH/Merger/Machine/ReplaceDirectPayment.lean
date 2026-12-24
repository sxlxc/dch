module

public import DCH.Merger.Machine.ReplaceDirectInstall

import Mathlib.Tactic

/-! Charge the shortcut intervals to the same patch as the public report. The last 1024 ticks cover root reads and writes on either input side. -/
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

variable {plan : Plan x}
local notation "edit_" => RepairSlice.edit (Plan.slice plan)
local notation "fr_" => FringeInput (RepairSlice.part (Plan.slice plan)) (Slab.rev u) (SplicePost.view (Opened.post x)) lo hi T
local notation "targ_" => RepairSlice.forward (Plan.slice plan)
local notation "inv_" => RepairSlice.reverse (Plan.slice plan)
local notation "back_" => SpliceView.Valid.packetArray (SplicePost.valid (Opened.post x)) (Opened.back x)

variable {seq : Scans plan}
local notation "first_" => Spine.address (SiteEnd.point (Slab.high u)) (RepairSlice.i (Plan.slice plan))
local notation "last_" => Spine.address (SiteEnd.point (Slab.high u)) (RepairSlice.j (Plan.slice plan))
local notation "leads_" => Spine.Leads.load (StorageView.leads cells_) (StorageView.links cells_) d
  (Slab.ids u) first_ last_ lo hi

variable {ret : Outcome seq}
local notation "stored_" => Outcome.image ret
local notation "res_" => ResultData.result ret
local notation "repAfter" => directPotential (J) d (Sites.selected targ_)
  (Finset.image PointCertificate.origin (Opposite.selections inv_))
  (Sites.energy targ_) (Opposite.energy inv_) csp prepareScale (Spine.credit targ_ inv_)
local notation "repBefore" => directPotential I d (Sites.selected (Slab.whole u))
  (Finset.image PointCertificate.origin (Opposite.selections (Slab.rev u)))
  (Sites.energy (Slab.whole u)) (Opposite.energy (Slab.rev u)) csp prepareScale
  (Spine.credit (Slab.whole u) (Slab.rev u))

variable {edge : Fields} {tags fixed newTags newFixed : Point→EdgeNames}
  {store : CutStore} {sweep : Sweep} {N : Finset Shortcut}
local notation "called_" => Outcome.Runs ret cells_ (Stations.Guide.contacts guide) handle lo hi reuse
local notation "correct_" => Outcome.Checked ret cells_ handle lo hi reuse csp

local notation "swept_" => ReverseJobs.Run (Plan.phase plan) (SplicePost.view (Opened.post x))
  (Slab.rev u) inv_ (Scans.built seq) (CutStore.ranges store) (CutStore.edge store) (Opened.reverseLinks x fixed) sweep N
local notation "front_" => Plan.forwardCall plan edge tags
local notation "backCall_" => Opened.sweepCall x store fixed sweep

variable {P : Finset Shortcut} {front back : CutStore}
local notation "fresh_" => TimeM.ret front_
local notation "forwardSpace_" => ReadyCuts S T (Slab.G u) P (fields (Sites.certs targ_) (Sites.equalities targ_))
  (forwardZone S T P) (CutStore.ranges front) (CutStore.edge front)
local notation "reverseSpace_" => ReadyCuts T S (Slab.K u) N (fields (Opposite.selections inv_) (Opposite.crossings inv_))
  (reverseZone S T (Slab.G u)) (CutStore.ranges back) (CutStore.edge back)

open ClipAccess
variable {ports : SourceFace.Slots}
local notation "frontTape_" => Plan.FrontTape plan edge tags P newTags
local notation "backTape_" => Opened.BackTape x store fixed sweep N newFixed
local notation "draw_" => Plan.frontDraw plan edge tags
local notation "drawBack_" => Opened.backDraw x store fixed sweep

variable {inst : Installation x}
local notation "newPins_" => Installation.pinCall inst seq cells_ edge store fixed
local notation "fee_" => Installation.work inst seq cells_ edge store fixed (Stations.Guide.contacts guide) ports
local notation "installed_" => Installed inst ret cells_ edge store fixed (Stations.Guide.contacts guide) ports
local notation "writes_" => Writes inst seq edge store fixed

def installScale : ℕ := 120000000000

def reserve (A B chosen other : Finset Point) (e f csp : ℕ) :=
  1700*46400*columnPotential A B+(installScale+1)*(214*archivePotential A B chosen other e f csp)

def balance (I : Inputs) (d : Bool) (chosen other : Finset Point) (e f csp credit : ℕ) :=
  4*directPotential I d chosen other e f csp prepareScale credit+
    reserve (I.side (!d)).toFinset (I.side d).toFinset chosen other e f csp

def rate (csp : ℕ) := 4*directRate csp prepareScale+replacementConstant csp installScale

theorem balance_swap (I : Inputs) (d : Bool) (a b : Finset Point) (x y csp credit : ℕ) :
    balance I d a b x y csp credit=balance I (!d) b a y x csp credit := by
  unfold balance directPotential reserve
  rw [dualPotential_swap I d,Bool.not_not,archivePotential_swap,columnPotential_swap]

private theorem pay {entry effort m z n csp output oldA newA before after
    time ticks left right : ℕ}
    (charge : entry+effort+207*m+213*z+214*newA ≤
      214*oldA+214*(phaseFee csp n+6*((csp+3)*n))+26*207+170*213)
    (front : left≤4764*n+306*z+42334)
    (back : right+46400*after≤372800*effort+46400*before+143200*n+68568001)
    (fee : time≤4*ticks+1700*(left+right)+1160*n+5794) :
    time+1024+(1700*46400*after+(installScale+1)*(214*newA))≤
      4*ticks+(1700*46400*before+(installScale+1)*(214*oldA))+
      replacementConstant csp installScale*(1+n+output) := by
  rw [← Nat.add_assoc (4*ticks)]
  apply settle_publication charge (le_refl (installScale*prefixVolume entry effort m z n))
  unfold installScale prefixVolume
  omega

def initial (u : Slab I d) (csp : ℕ) :=
  balance I d u.whole.selected (u.rev.selections.image PointCertificate.origin)
    u.whole.energy u.rev.energy csp (Spine.credit u.whole u.rev)

def remaining (plan : Plan x) (csp : ℕ) :=
  balance (J) d plan.slice.forward.selected (plan.slice.reverse.selections.image PointCertificate.origin)
    plan.slice.forward.energy plan.slice.reverse.energy csp (Spine.credit plan.slice.forward plan.slice.reverse)

theorem Installed.paid (installed : installed_) (ok : correct_) (run : called_) :
    ret.work cells_ lo hi+fee_+1024+remaining plan csp≤ initial u csp+
      rate csp*(1+L.length+ret.result.output.length) := by
  have core := ok.result.amortized run.phases ok.scans ok.repair run.setup seq.ticks le_rfl
  have extra := pay (output:=ret.result.output.length) ok.repair.bill.charge
    installed.frontCost installed.backCost installed.cost
  unfold initial remaining balance reserve rate
  rw [fixedSide,Nat.add_mul _ (replacementConstant csp installScale),Nat.mul_assoc 4]
  omega

end Direct

end DCH.Merger.Physical.PaperReplace
