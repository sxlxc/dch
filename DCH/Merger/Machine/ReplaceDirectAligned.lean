module

public import DCH.Merger.Machine.ReplaceDirectPlacement
public import DCH.Merger.Machine.ReplaceTableCarry

import Mathlib.Tactic

/-! The shortcut placement preserves every slot and event. The renewed certificate has proper outer crossings and the restored spacing in both directions. -/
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

structure Archive {X Y : Finset Point} (table : CandidateTable X) (other : CandidateTable Y)
    (G K : Finset Shortcut) where
  low : SiteEnd X Y G
  high : SiteEnd X Y G
  main : Sites table low high
  rev : Opposite (K:=K) other main.bands

structure Aligned (plan : Plan x) (a : Archive u.table x.next P N) : Prop where
  ready : Exchange.Ready a.main a.rev
  same : Spine.SameCells plan.slice.forward plan.slice.reverse a.main a.rev
  low : a.low.point=plan.slice.a.point
  energy : a.main.energy=plan.slice.forward.energy
  reverse : a.rev.energy=plan.slice.reverse.energy
  selections : a.main.selected=plan.slice.forward.selected
  others : a.rev.selections.image PointCertificate.origin=plan.slice.reverse.selections.image PointCertificate.origin

theorem Outcome.Checked.align (ok : correct_) (rep : rep_) (up : forwardSpace_) (down : reverseSpace_) :
    ∃a : Archive u.table x.next P N,Aligned plan a := by
  let keep := up.toPreserves
  have sub : plan.slice.forward.markerSet⊆fields plan.slice.forward.certs plan.slice.forward.equalities :=
    plan.slice.forward.marker_fields.subset
  obtain ⟨rv,blocks,ends,energy⟩ := keep.opposite plan.slice.forward sub plan.slice.reverse
  have covered : endMarks rv.ends⊆fields plan.slice.reverse.selections plan.slice.reverse.crossings := by
    rw [ends,plan.slice.reverse.marker_fields]
  obtain ⟨now,same⟩ := down.toPreserves.renew rv covered
  have markers : fields now.selections now.crossings=fields plan.slice.reverse.selections plan.slice.reverse.crossings := by
    rw [←now.marker_fields,same.marked,ends,plan.slice.reverse.marker_fields]
  let a : Archive u.table x.next P N := ⟨_,_,keep.sites plan.slice.forward sub,now⟩
  have loEq : a.low.point=plan.slice.a.point := keep.point _
  have hiEq : a.high.point=plan.slice.b.point := keep.point _
  obtain ⟨fr⟩ := ok.repair.fringe
  have geo : Exchange.Geometry S T P N := ⟨fr.gp,fr.dis,keep.cuts,down.toPreserves.cuts⟩
  have br := ok.start.region
  have bound := Exchange.Braced.anchored rep.ready.boundaries geo x.post.valid br.left br.right
    (loEq.trans ok.repair.bill.low) (hiEq.trans ok.repair.bill.high) br.bracket.1 br.bracket.2
  refine ⟨a,⟨bound,keep.forward_spacing _ _ up.spacing,?_⟩,
    ⟨keep.slots _ _,?_,hiEq,?_⟩,loEq,keep.energy _ _,same.energy.trans energy,keep.origins _ _,?_⟩
  · change SpliceView.SpacedOn S N (fields now.selections now.crossings) _
    rw [markers]
    exact reverse_spacing keep down.spacing
  · have eq := same.codes
    rw [blocks] at eq
    exact ReversePatch.same eq
  · have keys : Stations.keys a.main=Stations.keys plan.slice.forward := by
      simp only [Stations.keys,List.map_cons,record_owner_keys,a,keep.keys,keep.key]
    have eq := congrArg (List.filterMap crossingOf) keys
    simpa only [Stations.keys,List.filterMap_map,crossingPoints,Function.comp_def] using eq
  · have eq : rv.selections=plan.slice.reverse.selections := by rw [Opposite.selections,ends];rfl
    exact same.origins.trans (congrArg (Finset.image PointCertificate.origin) eq)

end Direct

end DCH.Merger.Physical.PaperReplace
