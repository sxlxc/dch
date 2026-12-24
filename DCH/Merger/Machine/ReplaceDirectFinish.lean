module

public import DCH.Merger.Machine.ReplaceDirectOutcome

import Mathlib.Tactic

/-! The callback and repair use the forward stream and the linked interval of the computed phase run. Both crossing tables refer to the new bridge image. -/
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

theorem Scans.Valid.finish (scanned : seq.Valid cells_ lo hi) (checked : plan.Valid lo hi csp)
    (opened : Open x handle lo hi reuse) (rep : rep_)
    (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) :
    ∃ret : Outcome seq,ret.run cells_ ∧ ret.Valid cells_ csp := by
  have base := rep.bridge
  unfold SourceImage.links at base
  obtain ⟨_,tab⟩ := base.ready
  have events : Recorded I u.whole := recorded tab.legal gp ex rep.marks.geometry.localCut rep.ready.domain
  obtain ⟨entry⟩ := opened.entry
  obtain ⟨fr⟩ := checked.fringe
  let w := checked.window opened fr
  have shown := x.post.pivot_visible legal
  have pair := fun q m => (scanned.images q m).pair
  have hit := fun q m => (scanned.images q m).hit
  obtain ⟨state,items,fee,result,loc,es,addr,rays,atlas,done⟩ :=
    w.bridge entry base legal gp gp' ex ex' opened.bases events fr shown rep.live rep.seen plan.phase
      checked.reached checked.gap pair hit gone opened.cleared checked.bill
  have margins := checked.boundaries opened rep
  obtain ⟨tags,cache,elapsed,posted,seen,indexed,cost⟩ :=
    done.dispatch w entry legal gp' ex' events rep.seen scanned.emitted_ok pair hit fr checked.gap
      plan.phase checked.reached scanned.window scanned.after (scanned.after.valid scanned.resident)
      rep.indexed (scanned.prior.valid rep.live) scanned.prior scanned.fresh scanned.back
      (fun _ edges => edges.at_margins margins scanned.resident)
  exact ⟨⟨result,loc,es,addr,rays,atlas,tags,cache,elapsed⟩,
    posted,⟨state,items,fee,done⟩,seen,indexed,cost⟩

theorem Outcome.Valid.amortized (out : ret.Valid cells_ csp) (run : seq.Runs cells_ lo hi)
    (scanned : seq.Valid cells_ lo hi) (checked : plan.Valid lo hi csp)
    (read_ : plan.Reads cells_ guide.contacts)
    (spare : ℕ) (small : spare≤seq.ticks) :
    ret.work cells_ lo hi+spare+(repAfter)≤(repBefore)+directRate csp prepareScale*
      (1+L.length+ret.result.output.length) := by
  obtain ⟨state,items,fee,done⟩ := out.posted
  exact done.paid plan.phase x.post.fresh run.ledger checked.bill read_.bound scanned.readCost
    scanned.one read_.initial scanned.two scanned.charge out.cost small

end Direct

end DCH.Merger.Physical.PaperReplace
