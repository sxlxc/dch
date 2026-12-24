module

public import DCH.Merger.Machine.ReplaceDirectFunds

import Mathlib.Tactic

/-! Explicitly budget the newly allocated public event rows. The transient estimate keeps both state images live, plus the source, report and work buffers. -/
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

theorem Outcome.Checked.public_peak (ok : correct_)
    (inst : Installation x) (edge : Fields) (store : CutStore) (fixed : Point → EdgeNames)
    (contacts ports : SourceFace.Slots) :
    ret.result.peak≤openPeak s.heap L.length+inst.work seq cells_ edge store fixed contacts ports+
      4+ret.result.output.length := by
  obtain ⟨state,items,fee,done⟩ := ok.result.posted
  have cap := done.peak
  rw [done.batch.size] at cap
  have short := (List.length_filter_le (l:=EqualityIndex.interior plan.slice.edit.window.live)
    (fun q => (originalId I s.addr q).isNone)).trans (interior_le plan.slice.edit.window.live)
  have cost := (plan.cost_rows edge inst.tags).1
  have bound := ok.start.reads.source.size
  unfold Installation.work
  omega

def scratchRate (csp : ℕ) (budget : ℕ := rate csp) := 400+17*(endowment csp+2*budget)

def peak (prior after source public_ work n out : ℕ) :=
  prior+after+source+public_+16*work+n+out+64

theorem peak_bound {a b h y prior after public_ work out csp budget : ℕ}
    (live : a≤128*(1+I.left.length+I.right.length))
    (next : b≤128*(1+(J).left.length+(J).right.length))
    (heap : h≤9*(1+I.left.length+I.right.length))
    (open_ : y=h+5*L.length+4) (stop : public_≤y+work+4+out)
    (paid : work+after≤prior+budget*(1+L.length+out))
    (credit : prior≤endowment csp*(I.left.length+I.right.length))
    (reported : out≤(J).visible.length) :
    peak a b y public_ work L.length out≤scratchRate csp budget*(1+I.left.length+I.right.length+L.length) := by
  let limit := 1+I.left.length+I.right.length+L.length
  have total := result_count I d p L
  have small := reported.trans (visible_length _)
  have used := Nat.mul_le_mul_left budget (show 1+L.length+out≤2*limit by unfold limit;omega)
  rw [Nat.mul_left_comm] at used
  have old := Nat.mul_le_mul_left (endowment csp) (show I.left.length+I.right.length≤limit by unfold limit;omega)
  change _≤scratchRate csp budget*limit
  unfold peak scratchRate
  rw [Nat.add_mul,Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc]
  unfold limit at *
  omega

end Direct

end DCH.Merger.Physical.PaperReplace
