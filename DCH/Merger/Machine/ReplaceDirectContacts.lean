module

public import DCH.Merger.Machine.ReplaceDirectShells
public import DCH.Merger.Machine.ReplaceTapePorts
public import DCH.Merger.Machine.ReplaceFrontPorts

import Mathlib.Tactic

/-! Install the forward and reverse contact fields on precisely the redrawn tape strips. -/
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
def Plan.frontPorts (plan : Plan x) (edge : Fields) (tags : Point → EdgeNames)
    (ports : SourceFace.Slots) : TimeM ℕ SourceFace.Slots := do
  let localPorts ← plan.shellPatch tags ports
  writePorts x.v.heap (headers s.l s.r d) tags localPorts [plan.frontJob] [(plan.frontDraw edge tags).ret]

theorem Outcome.Checked.front_ports (step : correct_) (written : frontTape_)
    (labels : plan.Labels tags) (resident : rep_) (legal : LegalReplace I d p L)
    (index : PortIndex (cells d s.A s.B) V u.G ports) :
    let out := plan.frontPorts edge tags ports
    PortIndex (x.post.chain d) T P out.ret ∧
      out.time≤656*L.length+1310+7*(plan.frontDraw edge tags).time := by
  obtain ⟨entry⟩ := step.start.entry
  obtain ⟨fr⟩ := step.repair.fringe
  have same : UpperChain (discretize T u.G)=UpperChain (discretize T plan.retained) :=
    chain_eq_closure (by rw [discretize_exact,discretize_exact,plan.region])
  have src : ∀q∈UpperChain (discretize T plan.retained),NamesAt (x.post.chain d) q (tags q) := by
    rw [←same]
    exact labels.matchesAt
  have scan : ∀j∈[plan.frontJob],Scanned T plan.retained j.lo j.hi j.buf.middle := by
    intro j mem
    obtain rfl := List.mem_singleton.mp mem
    intro q pos
    rw [ClippedChain,plan.region]
    exact (cursor_read plan.clip.clip.cursor (Set.Ioo_subset_Icc_self fr.guard_span)).2.1 q pos
  obtain ⟨patch,cost⟩ := step.shell labels resident legal index
  obtain ⟨ready,paid⟩ := Pasted.refresh written (entry.scene.sources d) (entry.scene.points d) patch src scan
  have bill : 16*plan.frontJob.buf.middle.length+32*(plan.frontDraw edge tags).ret.rows.length+42≤
      (plan.frontDraw edge tags).time :=
    redrawAt_size x.v.heap (headers s.l s.r d) tags plan.frontJob _ _
  simp only [Plan.frontPorts,TimeM.ret_bind,TimeM.time_bind]
  refine ⟨ready,Nat.add_le_add cost (paid.trans ?_)⟩
  simp only [readCount,newPoints,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_cons,List.length_nil]
  omega

theorem Outcome.Checked.back_ports (step : correct_) (run : swept_)
    (written : backTape_) (stored : store.Linked s d u.K fixed) (index : PortIndex (cells (!d) s.A s.B) S u.K ports) :
    let out := x.backPorts store fixed sweep ports
    PortIndex (x.post.chain (!d)) S N out.ret ∧ out.time≤7*(x.backDraw store fixed sweep).time := by
  obtain ⟨entry⟩ := step.start.entry
  have same : x.post.chain (!d)=cells (!d) s.A s.B := by cases d <;> rfl
  have ps := entry.scene.points (!d)
  rw [fixedSide] at ps
  obtain ⟨_,valid⟩ := run.queue.valid (Z:=reverseZone S T u.G) run.sub
  have size : sweep.jobs.length=(x.sweepCall store fixed sweep).ret.1.length :=
    run.installed.aligned.length_eq
  have scan (j) (m : j∈sweep.jobs) : Scanned S u.K j.lo j.hi j.buf.middle := by
    obtain ⟨_,cur,pos,buf⟩ := (valid j m).scan
    rw [buf]
    exact (cursor_read cur pos).2.1
  exact Pasted.write_ports (ps':=(x.sweepCall store fixed sweep).ret.1) written size
    (entry.scene.sources (!d)) ps (by rw [same];exact index) (by rw [same];exact stored.2) scan


end Direct

end DCH.Merger.Physical.PaperReplace
