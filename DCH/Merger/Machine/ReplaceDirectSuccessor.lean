module

public import DCH.Merger.Machine.ReplaceDirectInterpret

import Mathlib.Tactic

/-! The resulting archive and all the newly written fields present the same representation as at entry. Changing shortcuts preserves the charged potential. -/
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

def Installation.next (inst : Installation x) (ret : Outcome seq) (cells_ : StorageView)
    (edge : Fields) (store : CutStore) (fixed : Point→EdgeNames) (contacts ports : SourceFace.Slots) :
    Model (J) d S :=
  ⟨ret.image,u.table,x.next,inst.P,inst.N,inst.archive,
    inst.moving plan edge contacts,inst.stationary store fixed ports,
    seq.links,(inst.pinCall seq cells_ edge store fixed).ret,ret.tags,ret.cache⟩

local notation "next_" => Installation.next inst ret cells_ edge store fixed (Stations.Guide.contacts guide) ports

theorem Outcome.cells (ret : Outcome seq) (g : Bool) : cells g ret.image.A ret.image.B=x.post.chain g := by
  cases g <;> rfl

theorem Installed.next_valid (installed : installed_) (renewed : ret.Renewed)
    (bounded : s.heap.keys.card≤footprintBound I) : (next_).Valid := by
  refine ⟨by rw [fixedSide],renewed.bridge,renewed.eqs,renewed.live bounded,installed.aligned.ready,?_,?_,
    installed.live,installed.pins,installed.seen,installed.indexed⟩
  · change (inst.moving plan edge guide.contacts).Valid (cells d ret.image.A ret.image.B) T inst.P
    rw [ret.cells]
    exact installed.moving
  · change (inst.stationary store fixed ports).Valid (cells (!d) ret.image.A ret.image.B) S inst.N
    rw [ret.cells]
    exact installed.stationary

theorem Installed.next_phi (installed : installed_) (csp : ℕ) :
    (next_).phi csp=remaining plan csp := by
  have al := installed.aligned
  change balance (J) d inst.archive.main.selected
    (inst.archive.rev.selections.image PointCertificate.origin)
    inst.archive.main.energy inst.archive.rev.energy csp (Spine.credit inst.archive.main inst.archive.rev)=_
  unfold remaining Spine.credit ReversePatch.count ReversePatch.held
  rw [al.selections,al.others,al.energy,al.reverse,al.same.forward,al.same.reverse]

end Direct

end DCH.Merger.Physical.PaperReplace
