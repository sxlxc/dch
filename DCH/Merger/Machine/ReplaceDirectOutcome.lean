module

public import DCH.Merger.Machine.ReplaceDirectExecute

import Mathlib.Tactic

/-! The result packages the public bridge state, its addresses, the shared marker and edge tables, and the dispatch time on the same list. -/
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

structure ResultData {α : Type} (_trace : α) (State Chart : Type) where
  result : CallResult State
  loc : LocatorTable
  names : List Item
  addr : Tagged→ℕ
  rays : Ray→Option RayRow
  atlas : Chart
  tags : Spine.Markers
  cache : Spine.Cache
  elapsed : ℕ

abbrev Outcome (seq : Scans plan) := ResultData seq (Difference.State d)
  (Atlas (J) (fun g => SharedHandle.Creation.cells g (x.post.chain false) (x.post.chain true)))

def Outcome.image (ret : Outcome seq) : SourceImage (J) :=
  ⟨ret.result.state.heap,s.root,s.l,s.r,x.post.chain false,x.post.chain true,ret.names,x.room,s.dir,ret.addr,
    ret.rays,ret.atlas,survivingSlots I s.slots⟩

def Outcome.run (ret : Outcome seq) (cells_ : StorageView) :=
  Difference.Dispatch cells_.links seq.links cells_.markers cells_.cache first_ last_
    (inward x.post.view false plan.slice.i.point) (inward x.post.view true plan.slice.j.point)
    seq.src d x.t x.v seq.cut.old seq.cut.fresh (Spine.rows plan.slice.edit.window.live).ret
    (ReversePatch.packet seq.emitted).ret ret.tags ret.cache ret.result ret.elapsed

def Outcome.work (ret : Outcome seq) (cells_ : StorageView) (lo hi : Point) :=
  plan.prepareCost+(cells_.leads.load cells_.links d u.ids first_ last_ lo hi).time+
    seq.forward+seq.reverse+seq.ticks+ret.elapsed

structure Outcome.Valid (ret : Outcome seq) (cells_ : StorageView) (csp : ℕ) : Prop where
  posted : ∃state items fee,Difference.Returned x.post x.v plan.slice.edit u.rev plan.slice.reverse
    cells_.links cells_.markers x.post.view seq.proposals x.room s.dir s.addr state items fee csp
    ret.result ret.loc ret.names ret.addr ret.rays ret.atlas
  seen : Spine.Labelled plan.slice.forward ret.tags (publicAt ret.addr)
  indexed : Spine.Cached d seq.links ret.cache plan.slice.forward plan.slice.reverse
  cost : ret.elapsed≤ret.result.time+12*plan.slice.n+6000*(interior plan.slice.edit.window.live).length+
    190*seq.cut.old.length+151*seq.cut.fresh.length+983

end Direct

end DCH.Merger.Physical.PaperReplace
