module

public import DCH.Merger.Machine.ReplaceDirectTapes
public import DCH.Merger.Machine.ReplaceShellPatch

import Mathlib.Tactic

/-! Retire contacts at the old shell and install the contact pointers on the replacement chain. -/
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
open ApplyShortcuts

def Plan.shellPatch (plan : Plan x) (tags : Point → EdgeNames) (ports : SourceFace.Slots) :=
  patchPorts x.v.heap (headers s.l s.r d) tags plan.clip.renew.left plan.clip.renew.right
    x.xs ports plan.clip.prepared.ret.2

theorem Outcome.Checked.shell (step : correct_) (labels : plan.Labels tags)
    (resident : rep_) (legal : LegalReplace I d p L)
    (index : PortIndex (cells d s.A s.B) V u.G ports) :
    let out := plan.shellPatch tags ports
    PortIndex (x.post.chain d) T plan.retained out.ret ∧ out.time≤656*L.length+1310 := by
  obtain ⟨ent⟩ := step.start.entry
  let renew := plan.clip.renew
  have low : x.post.guards.before.getLast?.map Cell.point=some renew.left.point :=
    (x.post.neighbors false).trans renew.column.1
  have high : x.post.guards.after_.head?.map Cell.point=some renew.right.point :=
    (x.post.neighbors true).trans renew.column.2
  obtain ⟨left,leftEq,lc⟩ := Option.map_eq_some_iff.mp low
  obtain ⟨right,rightEq,rc⟩ := Option.map_eq_some_iff.mp high
  obtain ⟨pre,cut⟩ := List.getLast?_eq_some_iff.mp leftEq
  obtain ⟨rest,back⟩ := List.head?_eq_some_iff.mp rightEq
  have edit : ShellEdit x.post.view V T (cells d s.A s.B) (x.post.chain d) left right x.xs := by
    refine ⟨SourceImage.points resident.bridge d,ent.scene.points d,⟨pre,rest,[x.post.guards.old],?_,?_⟩,
      x.post.valid,by rw [lc];exact renew.column.1,by rw [rc];exact renew.column.2⟩
    · simp [x.post.guards.source,cut,back,List.append_assoc]
    · simp [SplicePost.chain,patched,cut,back,List.append_assoc]
  have addr : left.addr=renew.left.addr := by
    have eq := renew.ports.1
    rw [ent.ports 7 (by decide),x.post.ports.2.2.1,leftEq] at eq
    exact Word.ptr.inj eq
  let ps := plan.clip.prepared.ret.2
  have rows : ps=centerPart (UpperChain (discretize T u.G)) renew.left.point.1 renew.right.point.1 :=
    plan.clip.clip.center
  have patched := edit.write (ent.scene.sources d) index labels.matchesAt
    (ps:=ps) (by rw [lc,rc];exact rows)
  have same : plan.shellPatch tags ports =
      patchPorts x.v.heap (headers s.l s.r d) tags left right x.xs ports ps := by
    change patchPorts _ _ _ renew.left renew.right _ _ ps=_
    simp only [patchPorts,clearShells,addr,rc]
  have short : ps.length≤6*(L.length+2) := by
    rw [rows,←congrArg List.length x.post.fresh]
    exact (center_sizes x.post.valid legal.shrinking (u:=renew.left) (v:=renew.right)
      renew.column.1 renew.column.2 resident.marks.geometry).2
  have len : x.xs.length=L.length := by simpa using congrArg List.length x.post.packetPoints
  rw [same]
  refine ⟨?_,(patch_time ..).trans (by omega)⟩
  intro c f arc lt q
  rw [ClippedChain,plan.region]
  exact patched c f arc lt q


end Direct

end DCH.Merger.Physical.PaperReplace
