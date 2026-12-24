module

public import DCH.Merger.Machine.ReplaceDirectPlan

import Mathlib.Tactic

/-! Charge the source, clipping cursor, split-array setup, the 801-step guard read and the candidate update to the entry account. -/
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

theorem Plan.Reads.bound (read_ : plan.Reads cells_ guide.contacts) :
    plan.prepareCost≤prepareScale*(entryWork plan.box L.length+1+L.length) := by
  have extent := read_.extents.2.1
  have paid := start_budget (prefix_paid d L.length) plan.clip plan.box
  unfold Plan.prepareCost prepareScale
  unfold prefixAllowance at paid
  rw [Nat.add_mul] at paid ⊢
  omega

theorem Plan.Reads.initial (read_ : plan.Reads cells_ guide.contacts) :
    SplitArray.potential plan.array.keys.size≤entryWork plan.box L.length := by
  obtain ⟨_,size,_⟩ := read_.entries
  exact (plan.box.potential plan.array size).trans (by unfold entryWork;omega)

def Plan.Valid.window (checked : plan.Valid lo hi csp) (opened : Open x handle lo hi reuse)
    (fr : fr_) : WindowGeometry (I:=I) (d:=d) (p:=p) (L:=L) edit_ :=
  ⟨x.post.view,fr.edit,lo,hi,fr.left,fr.right,checked.bill.low,checked.bill.high,
    plan.slice.part.before.order.trans_lt (fr.width.trans_le plan.slice.part.after.order),
    fr.low.1,fr.high.2,fr.cuts,fun g m => (fr.cuts g m).shrink Set.Subset.rfl fr.shrink,
    opened.region.domain⟩

theorem Plan.Valid.boundaries (checked : plan.Valid lo hi csp) (opened : Open x handle lo hi reuse)
    (rep : rep_) : Exchange.Braced plan.slice.a plan.slice.b u.K := by
  obtain ⟨fr⟩ := checked.fringe
  exact (checked.window opened fr).braced fr opened.region.bracket rep.ready

end Direct

end DCH.Merger.Physical.PaperReplace
