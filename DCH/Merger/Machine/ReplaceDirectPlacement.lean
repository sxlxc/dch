module

public import DCH.Merger.Machine.ReplaceDirectSweep
public import DCH.Merger.Machine.ReplaceTapeBack
public import DCH.Merger.Machine.ReplaceTapeFront

import Mathlib.Tactic

/-! Connect the writes from the two shortcut routines to their two new extent stores. Both costs use the same output windows and retained margins. -/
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

def Plan.Placement (plan : Plan x) (edge : Fields) (tags : Point→EdgeNames)
    (P : Finset Shortcut) (front : CutStore) :=
  let cuts := (plan.forwardCall edge tags).ret
  (∃left middle right,Placed (forwardZone S T u.G) plan.slice.edit.markers (plan.slice.edit.runGaps plan.region)
      plan.slice.i.toRight.1 plan.slice.j.toLeft.1 plan.updatedRanges left middle right cuts ∧
      front.ranges=left++cuts.1.2++right ∧ P=wings left right ∪ cuts.1.1.family) ∧ front.edge=cuts.2

def OpenedPlacement (x : Opened s u p L) (store : CutStore) (fixed : Point→EdgeNames)
    (sweep : Sweep) (back : CutStore) :=
  let result := (x.sweepCall store fixed sweep).ret
  Applied store.ranges result.1 back.ranges ∧ back.edge=result.2

theorem Outcome.Checked.forward_cuts (ok : correct_) (call : called_) (rep : rep_)
    (inc : Incidences u.ranges edge) :
    ∃tags P front,plan.Labels tags ∧ plan.Placement edge tags P front ∧
      ReadyCuts S T u.G P (fields plan.slice.forward.certs plan.slice.forward.equalities)
        (forwardZone S T P) front.ranges front.edge ∧
      (plan.forwardCall edge tags).time≤4764*L.length+306*plan.slice.edit.window.live.records.length+42334 := by
  obtain ⟨fr⟩ := ok.repair.fringe
  obtain ⟨tags,labels⟩ := plan.label_projection
  obtain ⟨installed,cost⟩ := ok.repair.forward ok.start call.setup rep inc labels
  have prev := call.setup.extents.2.2
  have geo := prev.geometry
  obtain ⟨left,middle,right,split,_,good⟩ := installed.global fr ok.repair.gap prev.extents
    (fun k m => ⟨geo.effective k m,geo.localCut k m⟩)
  let cuts := (plan.forwardCall edge tags).ret
  exact ⟨tags,wings left right ∪ cuts.1.1.family,⟨left++cuts.1.2++right,cuts.2⟩,
    labels,⟨⟨left,middle,right,split,rfl,rfl⟩,rfl⟩,good,cost⟩

theorem Outcome.Checked.reverse_cuts (ok : correct_) (legal : LegalReplace I d p L)
    (stored : store.Linked s d u.K fixed) :
    ∃sweep N back,ReverseJobs.Run plan.phase x.post.view u.rev plan.slice.reverse seq.built
        store.ranges store.edge (x.reverseLinks fixed) sweep N ∧ OpenedPlacement x store fixed sweep back ∧
      ReadyCuts T S u.K N (fields plan.slice.reverse.selections plan.slice.reverse.crossings)
        (reverseZone S T u.G) back.ranges back.edge ∧
      (x.sweepCall store fixed sweep).time+46400*columnPotential S T≤
        372800*plan.effort+46400*columnPotential S V+143200*L.length+68568001 := by
  obtain ⟨sweep,N,run⟩ := ok.sweep_exists stored
  obtain ⟨rows,applied,ready_⟩ := ok.update_reverse legal run
  exact ⟨sweep,N,⟨rows,(x.sweepCall store fixed sweep).ret.2⟩,run,⟨applied,rfl⟩,ready_,sweep_paid run⟩

end Direct

end DCH.Merger.Physical.PaperReplace
