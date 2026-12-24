module

public import DCH.Merger.Machine.ReplaceDirectFinish
public import DCH.Merger.Machine.ReplaceSeparatedPublic
public import DCH.Merger.Machine.CreatePublic

import Mathlib.Tactic

/-! The same execution returns a valid public locator table, exact ordered report and input cells ready for a subsequent source splice. -/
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

def footprintBound (I : Inputs) := 5*(1+I.left.length+I.right.length)+I.eventSet.card

theorem footprint_linear (I : Inputs) : footprintBound I≤9*(1+I.left.length+I.right.length) := by
  have := event_count I
  unfold footprintBound
  omega

structure Outcome.Renewed (ret : Outcome seq) : Prop where
  bridge : ret.image.links
  eqs : ret.image.cache
  locators : ret.loc.Valid (J)
  links : ∀q∈(J).points,ret.loc.locate q=locate ret.image.es q
  read : ∀q∈(J).visible,(wideInterface (Difference.program d)).read ret.result.state (ret.loc.locate q)=some q
  report : ret.result.output=(I.report (J)).map ret.loc.locate
  preserved : ∀q∈I.visible,q∈(J).visible → ret.loc.locate q=locate s.es q
  bases : (basesOf s.A s.B).update (basesOf ret.image.A ret.image.B) I d p
    (x.xs.map fun c => (c.point,c.base))
  persistent : ∀a∈I.eventSet,a∈(J).eventSet → ret.image.addr a=s.addr a
  live : s.heap.keys.card≤footprintBound I → ret.image.heap.keys.card≤footprintBound (J)

theorem Outcome.Valid.renewed (out : ret.Valid cells_ csp) (opened : Open x handle lo hi reuse)
    (rep : rep_) (gp : GeneralPosition (J).points) (ex : exclusive (J)) :
    ret.Renewed := by
  obtain ⟨state,items,fee,done⟩ := out.posted
  obtain ⟨entry⟩ := opened.entry
  have base := rep.bridge
  unfold SourceImage.links at base
  have call := done.public_
  refine ⟨done.ready,done.next_slots entry base rep.eqs gp ex,call.valid,
    fun q m => (call.points _ m).trans (done.located _ m).symm,call.readable,call.report,call.stable,
    call.bases,done.common,?_⟩
  intro bound
  obtain ⟨_,tab⟩ := base.ready
  have shape := x.post.source_count tab
  have size := opened.stored
  have balance := done.balance
  change ret.result.state.heap.keys.card≤footprintBound (J)
  unfold footprintBound at bound ⊢
  omega

end Direct

end DCH.Merger.Physical.PaperReplace
