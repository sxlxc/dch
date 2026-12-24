module

public import DCH.Merger.Machine.ReplaceDirectPins
public import DCH.Merger.Machine.ReplaceTurnPanel

import Mathlib.Tactic

/-! Both shortcut calls and their field writes on the spliced shared list. The archive describes the resulting cells. -/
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

structure Installation (x : Opened s u p L) where
  P : Finset Shortcut
  N : Finset Shortcut
  archive : Archive u.table x.next P N
  front : CutStore
  back : CutStore
  tags : Point → EdgeNames
  newTags : Point → EdgeNames
  newFixed : Point → EdgeNames
  sweep : Sweep

structure Writes (inst : Installation x) (seq : Scans plan) (edge : Fields) (store : CutStore)
    (fixed : Point→EdgeNames) : Prop where
  labels : plan.Labels inst.tags
  forward : plan.Placement edge inst.tags inst.P inst.front
  reverse : ReverseJobs.Run plan.phase x.post.view u.rev plan.slice.reverse seq.built
    store.ranges store.edge (x.reverseLinks fixed) inst.sweep inst.N
  applied : OpenedPlacement x store fixed inst.sweep inst.back
  leftTape : plan.FrontTape edge inst.tags inst.P inst.newTags
  rightTape : x.BackTape store fixed inst.sweep inst.N inst.newFixed

namespace Installation
variable (inst : Installation x)

def moving (plan : Plan x) (edge : Fields) (contacts : SourceFace.Slots) : Switch.Lane :=
  ⟨inst.front,inst.newTags,(plan.frontPorts edge inst.tags contacts).ret⟩

def stationary (store : CutStore) (fixed : Point→EdgeNames) (ports : SourceFace.Slots) : Switch.Lane :=
  ⟨inst.back,inst.newFixed,(x.backPorts store fixed inst.sweep ports).ret⟩

def pinCall (seq : Scans plan) (cells_ : StorageView) (edge : Fields) (store : CutStore)
    (fixed : Point→EdgeNames) :=
  plan.dualPins edge inst.tags store fixed inst.sweep cells_.pins seq.links seq.cut.fresh

def work (seq : Scans plan) (cells_ : StorageView) (edge : Fields) (store : CutStore)
    (fixed : Point→EdgeNames) (contacts ports : SourceFace.Slots) :=
  (plan.forwardCall edge inst.tags).time+(plan.frontDraw edge inst.tags).time+
  (plan.frontPorts edge inst.tags contacts).time+(x.sweepCall store fixed inst.sweep).time+
  (x.backDraw store fixed inst.sweep).time+(x.backPorts store fixed inst.sweep ports).time+
  (inst.pinCall seq cells_ edge store fixed).time

end Installation

structure Installed (inst : Installation x) (ret : Outcome seq) (cells_ : StorageView) (edge : Fields)
    (store : CutStore) (fixed : Point→EdgeNames) (contacts ports : SourceFace.Slots) : Prop where
  aligned : Aligned plan inst.archive
  moving : (inst.moving plan edge contacts).Valid (x.post.chain d) T inst.P
  stationary : (inst.stationary store fixed ports).Valid (x.post.chain (!d)) S inst.N
  pins : Spine.Anchored inst.archive.main inst.archive.rev (inst.pinCall seq cells_ edge store fixed).ret
  live : Spine.Resident seq.links inst.archive.main inst.archive.rev
  seen : Spine.Labelled inst.archive.main ret.tags (publicAt ret.addr)
  indexed : Spine.Cached d seq.links ret.cache inst.archive.main inst.archive.rev
  cost : inst.work seq cells_ edge store fixed contacts ports≤4*seq.ticks+
    1700*((plan.forwardCall edge inst.tags).time+(x.sweepCall store fixed inst.sweep).time)+1160*L.length+5794
  frontCost : (plan.forwardCall edge inst.tags).time≤4764*L.length+
    306*plan.slice.edit.window.live.records.length+42334
  backCost : (x.sweepCall store fixed inst.sweep).time+46400*columnPotential S T≤
    372800*plan.effort+46400*columnPotential S V+143200*L.length+68568001

end Direct

end DCH.Merger.Physical.PaperReplace
