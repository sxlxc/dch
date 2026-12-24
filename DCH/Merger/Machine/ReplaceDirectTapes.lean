module

public import DCH.Merger.Machine.ReplaceDirectAligned

import Mathlib.Tactic

/-! Use the placement witnesses to redraw both clipped tapes over the jobs actually visited. -/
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
def Plan.frontJob (r : Plan x) :=
  let a := r.slice.i.toRight.1
  let b := r.slice.j.toLeft.1
  singleJob a b (r.clip.clip.cursor.collect a b)
    (MarkerRead.narrow a b r.slice.edit.window.live.scanRows).ret

def Plan.frontDraw (r : Plan x) (edge : Fields) (tags : Point → EdgeNames) :=
  let j := r.frontJob
  redrawAt x.v.heap (headers s.l s.r d) tags j.lo j.hi j.buf (refreshLinks edge u.get r.jobs).ret
    (r.forwardCall edge tags).ret.1.2

def Plan.FrontTape (r : Plan x) (edge : Fields) (tags : Point → EdgeNames)
    (P : Finset Shortcut) (after : Point → EdgeNames) :=
  Pasted (x.post.chain d) T r.retained P tags after [r.frontJob] [(r.frontDraw edge tags).ret]

theorem Outcome.Checked.front_tape (step : correct_) (run : called_)
    (resident : rep_) (inc : Incidences u.ranges edge)
    (labels : plan.Labels tags) (linked : plan.Placement edge tags P front) :
    (∃after,plan.FrontTape edge tags P after) ∧
    (plan.frontDraw edge tags).time≤104*(plan.forwardCall edge tags).time := by
  obtain ⟨left,middle,right,done,_,eq⟩ := linked.1
  obtain ⟨entry⟩ := step.start.entry
  obtain ⟨fr⟩ := step.repair.fringe
  have prior := run.setup.extents.2.2
  have geo := prior.geometry
  have active (k) (mk : k∈plan.retained) := And.intro (geo.effective k mk) (geo.localCut k mk)
  have same : UpperChain (discretize T u.G)=UpperChain (discretize T plan.retained) :=
    chain_eq_closure (by rw [discretize_exact,discretize_exact,plan.region])
  have data : Reader (x.post.chain d) x.v.heap (headers s.l s.r d) T plan.retained plan.updatedRanges tags :=
    ⟨prior.extents,entry.scene.sources d,entry.scene.points d,geo.effective,by rw [←same];exact labels.matchesAt⟩
  have schedule := (fr.forward_plan plan.slice.edit).retain plan.region
  obtain ⟨low,high⟩ := fr.protected_limits plan.slice.edit active
  have run := data.front (rows:=plan.frontJob.rows) plan.clip.clip.cursor same (Set.Ioo_subset_Icc_self fr.guard_span)
    schedule (run.setup.links resident inc).1 (fr.tape_cover active) low high done
  rw [eq]
  refine ⟨run.1,run.2.trans (Nat.mul_le_mul_left 104 ?_)⟩
  let j := plan.frontJob
  let edges := (refreshLinks edge u.get plan.jobs).ret
  let calls := samples x.v.heap (headers s.l s.r d) tags
  have bill := (onHeap_cost j.lo j.hi plan.clip.clip.cursor edges x.v.heap (headers s.l s.r d) tags
    plan.slice.edit.window.live.scanRows).2.1
  simp only [installForward,TimeM.time_bind] at bill
  simp only [Plan.forwardCall,TimeM.time_bind]
  change (place j.lo j.buf edges calls j.rows).time≤_+
    (onHeap j.lo j.hi plan.clip.clip.cursor edges x.v.heap (headers s.l s.r d) tags plan.slice.edit.window.live.scanRows).time
  rw [bill]
  exact le_trans (Nat.le_add_right _ _) (le_trans (Nat.add_le_add_right (Nat.le_add_left ..) _) (Nat.le_add_left ..))

theorem Outcome.Checked.back_tape (ok : correct_) (run : swept_)
    (stored : store.Linked s d u.K fixed) :
    (∃after,x.BackTape store fixed sweep N after) ∧
    (x.backDraw store fixed sweep).time≤104*(x.sweepCall store fixed sweep).time := by
  obtain ⟨entry⟩ := ok.start.entry
  have same : x.post.chain (!d)=cells (!d) s.A s.B := by cases d <;> rfl
  have ps := entry.scene.points (!d)
  rw [fixedSide] at ps
  have data : Reader (x.post.chain (!d)) x.v.heap (headers s.l s.r (!d)) S u.K store.ranges fixed :=
    ⟨stored.1.2.1,entry.scene.sources (!d),ps,stored.1.1,by rw [same];exact stored.2⟩
  obtain ⟨order,valid⟩ := run.queue.valid (Z:=reverseZone S T u.G) run.sub
  have active := (ok.reverse_fields stored).1.active
  have cover := fun j m => Sites.tape_cover plan.slice.reverse active (valid j m)
  obtain ⟨written,charge⟩ := data.write_all (edge:=store.edge) (N:=N) cover valid run.installed.aligned
  refine ⟨written.paste order run.installed.off data.names,charge.trans ?_⟩
  simp only [Opened.sweepCall,Sweep.call,TimeM.time_bind,TimeM.time_tick]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left ..)


end Direct

end DCH.Merger.Physical.PaperReplace
