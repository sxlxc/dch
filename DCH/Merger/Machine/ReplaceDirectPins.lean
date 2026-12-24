module

public import DCH.Merger.Machine.ReplaceDirectPinRows
public import DCH.Merger.SearchSpineTableUpdate
public import DCH.Merger.Machine.ReplaceTableCost

import Mathlib.Tactic

/-! Write both pin tables and bound their combined time by the two tape jobs and the list splice. -/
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

open Stations Set
local notation "lc" => Prod.fst (SiteEnd.point (RepairSlice.i (Plan.slice plan)))
local notation "rc" => Prod.fst (SiteEnd.point (RepairSlice.j (Plan.slice plan)))

variable {book : Spine.PinTables} {h : Links.Store} {time : ℕ} {tape : Tape}
theorem Plan.cost_rows (plan : Plan x) (edge : Fields) (tags : Point → EdgeNames) :
    16*plan.slice.edit.window.live.records.length≤(plan.forwardCall edge tags).time ∧
      32*(plan.frontDraw edge tags).ret.rows.length≤(plan.frontDraw edge tags).time := by
  have draw : 16*plan.frontJob.buf.middle.length+32*(plan.frontDraw edge tags).ret.rows.length+42≤
      (plan.frontDraw edge tags).time :=
    redrawAt_size x.v.heap (headers s.l s.r d) tags plan.frontJob _ _
  refine ⟨?_,by omega⟩
  simp only [forwardCall,onHeap,TimeM.time_bind,(MarkerRead.narrow_run ..).2,Sites.scan_size]
  omega

def Plan.dualPins (plan : Plan x) (edge : Fields) (tags : Point → EdgeNames)
    (store : CutStore) (fixed : Point → EdgeNames) (sweep : Sweep)
    (book : Spine.PinTables) (h : ReversePatch.Links.Store) (tape : ReversePatch.Tape) :
    TimeM ℕ Spine.PinTables := do
  TimeM.tick 8
  let ps ← plan.pinRows edge tags
  let qs ← ClipAccess.bands sweep.jobs (x.backDraw store fixed sweep).ret
  book.write h tape ps qs

theorem Plan.pin_cost (box : plan.box.middle.length≤6*L.length+52)
    (fit : 14*tape.length≤time) :
    (plan.dualPins edge tags store fixed sweep book h tape).time ≤
      4*time+8*((plan.frontDraw edge tags).time+(x.backDraw store fixed sweep).time)+504*L.length+4484 := by
  let ps := plan.pinRows edge tags
  let qs := ClipAccess.bands sweep.jobs (x.backDraw store fixed sweep).ret
  have left : ps.ret.length≤2*plan.box.middle.length+(plan.frontDraw edge tags).ret.rows.length+2 :=
    collect_length ..
  have paid : ps.time=36*plan.box.middle.length+12*(plan.frontDraw edge tags).ret.rows.length+48 := by
    simp [ps,pinRows,collectRows]
  have low := (plan.cost_rows edge tags).2
  have high : qs.time+24*qs.ret.length≤8*(x.backDraw store fixed sweep).time := bands_size ..
  have install := book.cost h tape ps.ret qs.ret
  simp only [dualPins,TimeM.time_bind,TimeM.time_tick]
  change 8+(ps.time+(qs.time+(book.write h tape ps.ret qs.ret).time)) ≤ _
  omega


theorem Outcome.Checked.pins (ok : correct_) (run : called_) (rep : rep_)
    (leftTape : frontTape_) (rightTape : backTape_) (swept : swept_)
    {a : Archive u.table x.next P N} (aligned : Aligned plan a) :
    let writes := plan.dualPins edge tags store fixed sweep cells_.pins seq.links seq.cut.fresh
    Spine.Anchored a.main a.rev writes.ret ∧ writes.time≤
      4*seq.ticks+8*((draw_).time+(drawBack_).time)+504*L.length+4484 := by
  obtain ⟨fr⟩ := ok.repair.fringe
  obtain ⟨ps,left,len⟩ := ok.repair.pin_rows leftTape
  have valid := (swept.queue.valid (Z:=reverseZone S T u.G) swept.sub).2
  unfold Opened.BackTape at rightTape
  obtain ⟨sorted,qs⟩ := rightTape.bands valid
  have info := ok.scans
  have both := Spine.table_update info.prior info.after info.window info.visits swept info.resident
    rep.pins rep.ready.boundaries fr ok.repair.gap ok.start.region.domain ps left sorted qs
    (fun z off m => (rightTape.boundary _ off z rfl).mpr m)
  have cv : Spine.Cover a.main a.rev seq.cut.after := by
    unfold Spine.Cover
    rw [aligned.same.forward,ReversePatch.held,aligned.same.reverse,aligned.low,aligned.same.last]
    exact info.after
  refine ⟨Spine.Seated.index ?_ cv,Plan.pin_cost len (by have := run.phases.ledger.cost; omega)⟩
  rw [aligned.low,aligned.same.last]
  simpa only [Plan.dualPins,TimeM.ret_bind] using both

end Direct

end DCH.Merger.Physical.PaperReplace
