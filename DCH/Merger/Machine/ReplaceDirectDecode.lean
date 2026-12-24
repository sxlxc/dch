module

public import DCH.Merger.Machine.ReplaceDirectModel
public import DCH.Merger.Machine.ReplaceDecoded

import Mathlib.Tactic

/-! The two source links decide the branch. In the contact case the decoder supplies all three marks and the predecessor used at the clipped splice. -/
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

def Plan.Decoded (plan : Plan x) (ports : SourceFace.Slots) (edge : Fields) : Prop :=
  let c := plan.clip.clip.at_
  ∃data,(x.localRead ports edge).ret=some data ∧
    c.left=some data.left ∧ c.center=data.center ∧ c.right=some data.right ∧
    x.finger.before.head?=some data.pred

theorem Open.decode (step : Open x handle lo hi reuse) (resident : rep_)
    (inc : Incidences u.ranges edge) (plan : Plan x) :
    let out := x.localRead guide.contacts edge
    out.time≤624 ∧ (out.ret=none ↔ ¬SourceFace.Covered V u.G lo.1 hi.1) ∧
    (SourceFace.Covered V u.G lo.1 hi.1 → plan.Decoded guide.contacts edge) := by
  obtain ⟨tr,_,_,left,right⟩ := step.region.triple (SourceImage.points resident.bridge d) resident.ready.domain
  have index := resident.contacts.index
  let c := plan.clip.clip.at_
  have l : c.left.map MarkedVertex.p=some lo :=
    (congrArg SpliceView.leftEnd plan.clip.clip.same).trans step.reads.left
  have h : c.right.map MarkedVertex.p=some hi :=
    (congrArg SpliceView.rightEnd plan.clip.clip.same).trans step.reads.right
  have key : c.center.p=x.post.view.old := congrArg SpliceView.old plan.clip.clip.same
  obtain ⟨a,la,ml⟩ := Option.map_eq_some_iff.mp l
  obtain ⟨b,lb,mr⟩ := Option.map_eq_some_iff.mp h
  have marks : c.chain=u.marks := plan.clip.clip.source
  have ma : a∈u.marks := by rw [←marks];simp [ApplyShortcuts.Cursor.chain,la]
  have mb : b∈u.marks := by rw [←marks];simp [ApplyShortcuts.Cursor.chain,lb]
  have mc : c.center∈u.marks := by rw [←marks];simp [ApplyShortcuts.Cursor.chain]
  have idx := resident.marks
  have own := idx.geometry.owners
  have result := tr.decode idx.extents index inc idx.handles (ml.trans left.symm)
    (key.trans (x.post.old.trans x.post.guards.point.symm)) (mr.trans right.symm)
    (own _ ma) (own _ mc) (own _ mb)
  have iff_ : (x.localRead guide.contacts edge).ret=none ↔ ¬SourceFace.Covered V u.G lo.1 hi.1 := by
    rw [←left,←right]
    have valid := (source_adjacent tr.points tr.left tr.before).2.1
    exact result.1.trans (SourceFace.blank_iff idx.extents valid ⟨tr.before.le,tr.after.le⟩).symm
  refine ⟨decode_cost ..,iff_,fun visible => ?_⟩
  obtain ⟨data,found⟩ := Option.ne_none_iff_exists'.mp (mt iff_.mp (not_not.mpr visible))
  have value := result.2 data found
  have pred := idx.predecessor _ mc
  rw [key] at pred
  obtain ⟨old,hit⟩ := pred.cursor
  rw [ApplyShortcuts.cursor_unique old x.finger] at hit
  exact ⟨data,found,by rw [value];exact la,by rw [value],by rw [value];exact lb,by rw [value];exact hit⟩

end Direct

end DCH.Merger.Physical.PaperReplace
