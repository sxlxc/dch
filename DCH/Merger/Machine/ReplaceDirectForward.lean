module

public import DCH.Merger.Machine.ReplaceDirectCall
public import DCH.Merger.Machine.ReplaceCreateForward

import Mathlib.Tactic

/-! Rebuild the edited side's shortcuts from the forward scan. The bounds include link refresh, the local tape walk and each marker in the new window. -/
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
def Plan.retained (r : Plan x) :=
  SpliceView.retain u.G (ApplyShortcuts.apply r.clip.clip.at_ L).discard

def Plan.jobs (r : Plan x) :=
  ShortcutExtentRepair.writes (r.clip.clip.at_.owners L) u.get

def Plan.updatedRanges (r : Plan x) :=
  u.ranges.filterMap (ShortcutExtentRepair.after r.jobs)

def Plan.updatedLabels (r : Plan x) :=
  r.clip.renew.out.left++r.clip.tagged.ret++r.clip.renew.out.right

theorem Plan.region (r : Plan x) :
    clippedRegion (upperClosure T) r.retained=clippedRegion (upperClosure T) u.G := by
  have same := r.clip.clip.region
  rw [x.post.fresh] at same
  exact same

def Plan.forwardCall (r : Plan x) (edge : Fields) (tags : Point → EdgeNames) :
    TimeM ℕ LinkResult := do
  let changed ← refreshLinks edge u.get r.jobs
  ClipAccess.onHeap r.slice.i.toRight.1 r.slice.j.toLeft.1 r.clip.clip.cursor changed
    x.v.heap (headers s.l s.r d) tags r.slice.edit.window.live.scanRows

def Plan.Labels (r : Plan x) (tags : Point → EdgeNames) :=
  ClipAccess.Tags (x.post.chain d) (UpperChain (discretize T u.G)) r.updatedLabels tags

theorem Plan.label_projection (r : Plan x) :
    ∃tags,r.Labels tags :=
  ClipAccess.tags (upperChain_increasing _) r.clip.charged.2.2

theorem Plan.Reads.links (run : plan.Reads cells_ guide.contacts) (resident : rep_)
    (inc : Incidences u.ranges edge) :
    let out := refreshLinks edge u.get plan.jobs
    Incidences plan.updatedRanges out.ret ∧ out.time≤102 := by
  have source := plan.clip.clip.source
  have rep : ApplyShortcuts.Rep S V u.G plan.clip.clip.at_.chain :=
    source.symm ▸ resident.marks.geometry
  have got := plan.clip.clip.at_.correct L rep
  exact refresh_correct resident.marks.extents resident.marks.handles got inc run.extents.2.2.extents.order

theorem Plan.Valid.forward (ok : plan.Valid lo hi csp) (start : Open x handle lo hi reuse)
    (run : plan.Reads cells_ guide.contacts)
    (resident : rep_) (inc : Incidences u.ranges edge) (labels : plan.Labels tags) :
    let out := plan.forwardCall edge tags
    plan.slice.edit.Installed plan.region plan.updatedRanges out.ret ∧
    out.time≤4764*L.length+306*plan.slice.edit.window.live.records.length+42334 := by
  obtain ⟨entry⟩ := start.entry
  obtain ⟨fringe⟩ := ok.fringe
  obtain ⟨links,charge⟩ := run.links resident inc
  have updated := run.extents.2.2
  have rep := updated.geometry
  obtain ⟨installed,total⟩ := ClipAccess.from_labels fringe plan.slice.edit plan.clip.clip.cursor plan.region
    updated.extents links (fun g m => ⟨rep.effective g m,rep.localCut g m⟩) rep.separate
    labels (entry.scene.sources d) (entry.scene.points d)
  rw [x.post.fresh] at total
  simp only [Plan.forwardCall,TimeM.ret_bind,TimeM.time_bind]
  exact ⟨installed,by omega⟩


end Direct

end DCH.Merger.Physical.PaperReplace
