module

public import DCH.Merger.Machine.ReplaceDirectForward
public import DCH.Merger.Machine.ReplaceReverseStep

import Mathlib.Tactic

/-! Feed the actual reverse blocks into shortcut creation, retaining the column potential and the updated extent store. -/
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
theorem Outcome.Checked.reverse_fields (ok : correct_)
    (stored : store.Linked s d u.K fixed) :
    ExtentStore T S u.K store.ranges store.edge ∧ ShortcutRuns.JumpTable S store.ranges (x.reverseLinks fixed) := by
  obtain ⟨entry⟩ := ok.start.entry
  obtain ⟨fr⟩ := ok.repair.fringe
  obtain ⟨⟨active,index,inc⟩,valid⟩ := stored
  have same : x.post.chain (!d)=cells (!d) s.A s.B := by cases d <;> rfl
  have labels : ClipAccess.Tags (x.post.chain (!d)) (UpperChain (discretize S u.K))
      ((UpperChain (discretize S u.K)).map fixed) fixed := ⟨rfl,by rw [same];exact valid⟩
  have ps := entry.scene.points (!d)
  rw [fixedSide] at ps
  exact ⟨⟨fun k m => ⟨active k m,(fr.rev _ m).shrink fr.shrink Set.Subset.rfl⟩,index,inc⟩,
    labels.jump_table (entry.scene.sources (!d)) ps rfl index active index.separate⟩

theorem Outcome.Checked.kept (ok : correct_) (legal : LegalReplace I d p L) :
    Keeps u.rev plan.slice.reverse := by
  have shown : x.post.view.old∈upperVertices (S∪V : Finset Point) := by
    simpa only [Finset.union_comm S V,side_union,x.post.old] using mem_upperChain.mp legal.exposed
  have inputs {a b : SiteEnd S T u.G} (sites : Sites u.table a b) : sites.selected⊆S := by
    have one (z : SiteEnd S T u.G) : selectionsAt z⊆S := by
      cases z with
      | equality => exact Finset.empty_subset _
      | selected c => exact Finset.singleton_subset_iff.mpr (upperVertices_subset _ c.rays.vertex)
    induction sites with
    | done => exact one _
    | step _ _ ih => exact Finset.union_subset (one _) ih
  obtain ⟨fr⟩ := ok.repair.fringe
  intro c mc
  have now := live_origin fr shown c
  have here : c.origin∈V := upperVertices_subset _ c.rays.vertex
  have inside : c.origin∈interior (upperClosure ((J).side (!d)).toFinset) := by
    rw [fixedSide]
    exact interior_mono Set.inter_subset_left c.inside
  have saved := ok.repair.bill.selections d c.origin (List.mem_toFinset.mp here) (List.mem_toFinset.mp now)
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ mc)) inside
  exact ⟨now,(Finset.mem_union.mp saved).resolve_left (fun m =>
    Finset.disjoint_left.mp fr.dis (inputs _ m) now)⟩


theorem Outcome.Checked.sweep_exists (ok : correct_) (stored : store.Linked s d u.K fixed) :
    ∃sweep N, ReverseJobs.Run plan.phase x.post.view u.rev plan.slice.reverse seq.built
      store.ranges store.edge (x.reverseLinks fixed) sweep N := by
  obtain ⟨active,links⟩ := ok.reverse_fields stored
  exact ReverseJobs.execute ok.scans.visits ok.scans.sub active links

theorem sweep_paid (run : swept_) :
    (backCall_).time+46400*columnPotential S T≤
      372800*plan.effort+46400*columnPotential S V+143200*L.length+68568001 := by
  have paid := run.paid
  rw [x.post.fresh] at paid
  exact paid

theorem Outcome.Checked.update_reverse (ok : correct_) (legal : LegalReplace I d p L)
    (run : swept_) :
    let result := (backCall_).ret
    ∃next,Applied store.ranges result.1 next ∧
      ReadyCuts T S u.K N (fields plan.slice.reverse.selections plan.slice.reverse.crossings)
        (reverseZone S T u.G) next result.2 := by
  obtain ⟨fr⟩ := ok.repair.fringe
  have model := RoofSite.on_domains fr.gp fr.dis
    (fun k mk => (fr.cuts k mk).shrink (Set.Subset.rfl : upperClosure S⊆_) fr.shrink) ok.start.region.domain
  exact run.ready fr model (ok.kept legal) ok.repair.bill.low ok.repair.bill.high

end Direct

end DCH.Merger.Physical.PaperReplace
