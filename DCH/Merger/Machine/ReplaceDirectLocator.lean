module

public import DCH.Merger.Machine.ReplaceDirectSuccessor

import Mathlib.Tactic

/-! A locator reads its original handle and base coordinates. All surviving input handles keep their names, including those still below the union hull. -/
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

open ClipAccess
variable {X Y : Finset Point} {w : Model I d X} {v : Model I d (I.side (!d)).toFinset}
local notation "changes_" => LegalReplace I d p L
local notation "editIn_" => Model.Interior w p lo hi
local notation "contactIn_" => Model.Contact w lo hi
local notation "bases_" => basesOf (SourceImage.A (Model.source w)) (SourceImage.B (Model.source w))

namespace Model

def read (w : Model I d X) (a : ℕ) : TimeM ℕ (Option Point) := do
  TimeM.tick 5
  return payloadAt w.source.heap a

def locators (w : Model I d X) : LocatorTable :=
  ⟨w.loc,fun a => (w.read a).ret⟩

theorem Valid.read (ok : w.Valid) (p : Point) (mem : p∈I.points) :
    (w.read (w.loc p)).ret=some p ∧ (w.read (w.loc p)).time=5 := by
  refine ⟨?_,rfl⟩
  obtain ⟨_,state⟩ := ok.bridge.ready
  have owns : ∃g,p∈I.side g := by
    rcases Finset.mem_union.mp mem with m|m
    · exact ⟨false,List.mem_toFinset.mp m⟩
    · exact ⟨true,List.mem_toFinset.mp m⟩
  obtain ⟨g,hp⟩ := owns
  obtain ⟨q,hq,rfl⟩ := state.find hp
  obtain ⟨e,he,_,pt,id⟩ := state.members hq
  obtain ⟨base,hand⟩ := (state.refs e he).1
  obtain ⟨side,c,member,b⟩ := hand.owned
  obtain ⟨qpt,_,row,lk,x,y⟩ := hand.rows side c member
  have hx : c.point=q.point := qpt.trans pt.symm
  change payloadAt w.source.heap (locate w.source.es q.point)=some q.point
  have primary : FingerTree.Code.read w.source.heap e.addr 0=some (.ptr c.base) := by
    rw [b]
    exact hand.primary
  change w.source.heap.lookup c.base=some row at lk
  rw [id]
  simp [payloadAt,primary,lk,x,y,hx]

theorem Valid.locators (ok : w.Valid) : w.locators.Valid I :=
  fun p m => (ok.read p (upperVertices_subset _ (mem_upperChain.mp m))).1

end Model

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

variable {ports : SourceFace.Slots}
local notation "frontTape_" => Plan.FrontTape plan edge tags P newTags
local notation "backTape_" => Opened.BackTape x store fixed sweep N newFixed
local notation "draw_" => Plan.frontDraw plan edge tags
local notation "drawBack_" => Opened.backDraw x store fixed sweep

variable {inst : Installation x}
local notation "newPins_" => Installation.pinCall inst seq cells_ edge store fixed
local notation "fee_" => Installation.work inst seq cells_ edge store fixed (Stations.Guide.contacts guide) ports
local notation "installed_" => Installed inst ret cells_ edge store fixed (Stations.Guide.contacts guide) ports
local notation "writes_" => Writes inst seq edge store fixed

theorem Outcome.Valid.stable (out : ret.Valid cells_ csp) (base : s.links)
    (q : Point) (old : q∈I.points) (live : q∈(J).points) :
    locate ret.names q=locate s.es q := by
  obtain ⟨_,_,_,done⟩ := out.posted
  unfold SourceImage.links at base
  exact (done.located _ live).trans (x.post.allHandles q (base.coordinates.mpr old)).1

theorem Outcome.Renewed.output (out : ret.Renewed) :
    ret.result.output=(I.report (J)).map (locate ret.names) := by
  apply out.report.trans
  apply List.map_congr_left
  intro q m
  exact out.links q (upperVertices_subset _ (mem_upperChain.mp (List.mem_filter.mp m).1))

end Direct

end DCH.Merger.Physical.PaperReplace
