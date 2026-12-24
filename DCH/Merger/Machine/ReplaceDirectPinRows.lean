module

public import DCH.Merger.Machine.ReplaceDirectContacts
public import DCH.Merger.Machine.ReplacePinRows

import Mathlib.Tactic

/-! Read precisely the clipped vertex bands between the two selected guards. -/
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

def Plan.pinRows (plan : Plan x) (edge : Fields) (tags : Point → EdgeNames) :=
  collectRows plan.box (plan.frontDraw edge tags).ret.rows plan.slice.i.point.1
    plan.slice.i.toRight.1 plan.slice.j.toLeft.1 plan.slice.j.point.1

theorem Plan.Valid.pin_rows (ok : plan.Valid lo hi csp)
    (written : frontTape_) :
    Stations.Band (plan.pinRows edge tags).ret lc rc T P ∧
    (∀z : Point,z.1∉Icc lc rc → z∈ClippedChain T P → z∈ClippedChain T u.G) ∧
    plan.box.middle.length≤6*L.length+52 := by
  obtain ⟨h⟩ := ok.fringe
  have low : lc≤plan.slice.i.toRight.1 := owner_before false plan.slice.i
  have high : plan.slice.j.toLeft.1≤rc := neg_le_neg_iff.mp (owner_before true plan.slice.j)
  have inside := h.guard_span
  have pasted := written
  unfold Plan.FrontTape at pasted
  have agree (z : Point) (off : z.1∉Ioo plan.slice.i.toRight.1 plan.slice.j.toLeft.1) :
      z∈ClippedChain T u.G ↔ z∈ClippedChain T P := by
    have skip : OffJobs [plan.frontJob] z.1 := by
      intro j mem
      obtain rfl := List.mem_singleton.mp mem
      exact off
    have yes := pasted.boundary _ skip z rfl
    rw [ClippedChain,plan.region] at yes
    exact yes
  obtain ⟨strip,m,emitted⟩ := pasted.positions.member (job:=plan.frontJob) List.mem_cons_self
  have eq := List.mem_singleton.mp m
  subst strip
  obtain ⟨order,members⟩ := band_exact plan.clip.clip.cursor low high inside agree emitted.exactRows
  refine ⟨⟨order,members⟩,fun z off => (agree z ?_).mpr,?_⟩
  · exact fun pos => off ⟨low.trans pos.1.le,pos.2.le.trans high⟩
  have center : x.post.view.old.1∈Icc lc rc := ⟨low.trans inside.1.le,inside.2.le.trans high⟩
  have bound := (Sites.choice_size plan.slice.part h.edit h.left h.right h.first h.last
    (Finset.union_comm (I.side (!d)).toFinset (I.side d).toFinset ▸ h.oldGP) h.oldDis.symm h.cuts h.shrink h.owners h.owned h.separate h.apart h.spaced).2
  rw [x.post.fresh] at bound
  exact (cursor_read plan.clip.clip.cursor center).2.2.1.trans (by omega)


end Direct

end DCH.Merger.Physical.PaperReplace
