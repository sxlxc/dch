module

public import DCH.Merger.Machine.ReplaceDirectBounds

import Mathlib.Tactic

/-! Run both phases and the list update. The forward pass returns its
suspended splitter states in precisely the order read by the ledger.
The ledger also records the emitted reverse blocks and the old interval
walked before the splice. -/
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

structure Scans (plan : Plan x) where
  input : StationInput
  proposals : Point → Proposal
  src : SourceStream
  built : List (HeldSegment (I.side (!d)).toFinset u.K x.next)
  links : Links.Store
  cut : Cut
  emitted : Tape
  forward : ℕ
  reverse : ℕ
  ticks : ℕ

variable {seq : Scans plan}
local notation "first_" => Spine.address (SiteEnd.point (Slab.high u)) (RepairSlice.i (Plan.slice plan))
local notation "last_" => Spine.address (SiteEnd.point (Slab.high u)) (RepairSlice.j (Plan.slice plan))
local notation "leads_" => Spine.Leads.load (StorageView.leads cells_) (StorageView.links cells_) d
  (Slab.ids u) first_ last_ lo hi

structure Scans.Runs (seq : Scans plan) (cells_ : StorageView) (lo hi : Point) : Prop where
  load : (cells_.leads.load cells_.links d u.ids (Spine.address u.high.point plan.slice.i) (Spine.address u.high.point plan.slice.j) lo hi).ret=some seq.input
  front : readStreamTape seq.input.route u.sta plan.clip.renew.out.tape u.base u.valid plan.slice.part.live
    plan.array seq.input.head seq.input.seeds plan.phase.raw seq.src seq.forward
    (Spine.rows plan.slice.edit.window.live).ret
  ledger : Spine.Ledger plan.slice.edit x.post.view u.rev (x.post.valid.packetArray x.back) x.next
    (u.aux.guard u.faces) (u.aux.reader x.v.heap d) seq.built seq.src seq.reverse
    cells_.links (Spine.address u.high.point plan.slice.i) (Spine.address u.high.point plan.slice.j) seq.cut.fresh seq.links seq.cut.old seq.emitted seq.ticks

structure Scans.Valid (seq : Scans plan) (cells_ : StorageView) (lo hi : Point) : Prop where
  emitted_ok : Emission plan.slice.edit d u.selected u.owners u.faces seq.proposals seq.input.route seq.src
  images : ∀q∈interior plan.slice.edit.window.live,CrossingImage x.post.chain (seq.proposals q) q
  sub : seq.built <:+: plan.slice.reverse.blocks
  visits : VisitedSecond plan.phase x.post.view u.rev (x.post.valid.packetArray x.back) x.next
    (u.aux.guard u.faces) (u.aux.reader x.v.heap d) seq.built plan.slice.reverse.blocks
  resident : Spine.Resident seq.links plan.slice.forward plan.slice.reverse
  prior : Spine.Cover u.whole u.rev seq.cut.before
  after : Spine.Cover plan.slice.forward plan.slice.reverse seq.cut.after
  window : Spine.Window u.low.point u.high.point plan.slice.i.point plan.slice.j.point
    (inward x.post.view false plan.slice.i.point) (inward x.post.view true plan.slice.j.point) seq.cut
  fresh : seq.cut.fresh.Perm (plan.slice.edit.window.live.slots++seq.emitted.map ReversePatch.ready)
  back : seq.emitted.map ReversePatch.ready⊆ReversePatch.held plan.slice.reverse
  readCost : (cells_.leads.load cells_.links d u.ids (Spine.address u.high.point plan.slice.i) (Spine.address u.high.point plan.slice.j) lo hi).time≤452
  one : seq.forward≤60*plan.effort+SplitArray.potential plan.array.keys.size+9956
  two : seq.reverse+58*columnPotential S T≤466*plan.effort+58*columnPotential S V+179*x.post.view.fresh.length+85710
  charge : seq.ticks+Spine.credit plan.slice.forward plan.slice.reverse≤
    Spine.credit u.whole u.rev+48*plan.slice.edit.window.live.records.length+
    22368*plan.effort+8592*x.post.view.fresh.length+4114144

end Direct

end DCH.Merger.Physical.PaperReplace
