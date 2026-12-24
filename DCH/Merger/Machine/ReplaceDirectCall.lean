module

public import DCH.Merger.Machine.ReplaceDirectRenew

import Mathlib.Tactic

/-! A costed contact replacement through the public return, before creating new shortcuts. The geometric patch, all crossing requests, both scans and the changed intervals are produced by the proof. -/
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

structure Outcome.Runs (ret : Outcome seq) (cells_ : StorageView) (contacts : SourceFace.Slots)
    (handle : ℕ) (lo hi : Point) (reuse : Point→Option ℕ) : Prop where
  init : x.Reads handle lo hi reuse
  setup : plan.Reads cells_ contacts
  phases : seq.Runs cells_ lo hi
  publish : ret.run cells_

structure Outcome.Checked (ret : Outcome seq) (cells_ : StorageView) (handle : ℕ)
    (lo hi : Point) (reuse : Point→Option ℕ) (csp : ℕ) : Prop where
  start : Open x handle lo hi reuse
  repair : plan.Valid lo hi csp
  scans : seq.Valid cells_ lo hi
  result : ret.Valid cells_ csp
  renewed : ret.Renewed

def startPotential (u : Slab I d) (csp : ℕ) :=
  directPotential I d u.whole.selected (u.rev.selections.image PointCertificate.origin)
    u.whole.energy u.rev.energy csp prepareScale (Spine.credit u.whole u.rev)

def endPotential (plan : Plan x) (csp : ℕ) :=
  directPotential (J) d plan.slice.forward.selected (plan.slice.reverse.selections.image PointCertificate.origin)
    plan.slice.forward.energy plan.slice.reverse.energy csp prepareScale
    (Spine.credit plan.slice.forward plan.slice.reverse)

theorem Presented.replace (rep : rep_)
    (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (inside : hit_) (touched : contact_) (large : 125≤csp)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf s.A s.B).owns I q i) :
    ∃(x : Opened s u p L) (plan : Plan x) (seq : Scans plan) (ret : Outcome seq),
      ret.Runs cells_ guide.contacts (locate s.es p) lo hi reuse ∧
      ret.Checked cells_ (locate s.es p) lo hi reuse csp ∧
      ret.work cells_ lo hi+endPotential plan csp≤
        startPotential u csp+directRate csp prepareScale*(1+L.length+ret.result.output.length) := by
  obtain ⟨x,start⟩ := rep.enter legal gone ex ex' gp inside policy
  obtain ⟨plan,read_,checked⟩ := start.plan rep legal gp gp' ex ex' touched large
  obtain ⟨seq,run,scanned⟩ := checked.execute start read_ rep legal gp' ex'
  obtain ⟨ret,post,out⟩ := scanned.finish checked start rep legal gone gp gp' ex ex'
  have bill := out.amortized run scanned checked read_ 0 (Nat.zero_le _)
  rw [Nat.add_zero] at bill
  exact ⟨x,plan,seq,ret,⟨start.reads,read_,run,post⟩,
    ⟨start,checked,scanned,out,out.renewed start rep gp' ex'⟩,bill⟩

end Direct

end DCH.Merger.Physical.PaperReplace
