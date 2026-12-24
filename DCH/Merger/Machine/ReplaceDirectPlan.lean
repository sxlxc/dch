module

public import DCH.Merger.Machine.ReplaceDirectPresented

import Mathlib.Tactic

/-! Opening the clipped edit window and computing the geometric repair plan. The phase witnesses are specifications for the scans in the next step. -/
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

structure Plan (x : Opened s u p L) where
  clip : x.Clip
  slice : RepairSlice x
  array : ColumnArray (UpperChain (discretize ((I.replace d p L).side d).toFinset u.G))
  effort : ℕ
  phase : PhaseStream slice.edit array effort

def Plan.box (plan : Plan x) :=
  plan.clip.clip.cursor.collect plan.slice.i.point.1 plan.slice.j.point.1

def Plan.prepareCost (plan : Plan x) :=
  openTime d L.length+18+(22*L.length+56)+extentWork u.get plan.clip.clip.at_ L+
    beginWork plan.box L.length plan.clip.work+6

def prepareScale := prefixScale+1170

structure Plan.Reads (plan : Plan x) (cells_ : StorageView) (contacts : SourceFace.Slots) : Prop where
  extents : ExtentsReady u.ranges u.get plan.clip
  guards : x.post.DirectRead cells_.links (Spine.address u.high.point plan.slice.i)
    (Spine.address u.high.point plan.slice.j) cells_.pins.front contacts cells_.cache.regs
  entries : CursorResult plan.box plan.array plan.slice.i.point.1 plan.slice.j.point.1

structure Plan.Valid (plan : Plan x) (lo hi : Point) (csp : ℕ) : Prop where
  fringe : Nonempty (FringeInput plan.slice.part u.rev x.post.view lo hi T)
  reached : plan.slice.edit.old.Reached lo hi
  gap : plan.slice.edit.low.point.1<lo.1 ∧ hi.1<plan.slice.edit.high.point.1
  tape : PassTape plan.slice.part.live plan.phase.initial plan.array plan.phase.raw plan.phase.expenses
    plan.slice.edit.window.live.slots
  second : plan.phase.Second x.post.view u.rev (x.post.valid.packetArray x.back) plan.slice.reverse
  bill : PatchBudget (I:=I) (d:=d) (p:=p) (L:=L) plan.slice.edit u.rev plan.slice.reverse
    (entryWork plan.box L.length) plan.effort csp

theorem Open.plan (opened : Open x handle lo hi reuse) (rep : rep_)
    (legal : LegalReplace I d p L) (gp : GeneralPosition I.points)
    (gp' : GeneralPosition (J).points) (ex : exclusive I) (ex' : exclusive (J))
    (touched : contact_) (large : 125≤csp) :
    ∃plan : Plan x,plan.Reads cells_ guide.contacts ∧ plan.Valid lo hi csp := by
  obtain ⟨entry⟩ := opened.entry
  have br := opened.region
  obtain ⟨clip⟩ := entry.clip_entry legal br.left br.right rep.marks.geometry rep.labels x.finger
  obtain ⟨i,j,sl,array,limit,guards,entries,fringe,run,paid⟩ :=
    clip.begin_direct legal rep.marks.geometry (rep.access touched) rep.spacing br gp gp' ex ex'
      rep.live rep.pins rep.indexed rep.ready x.back x.next csp large
  obtain ⟨a,b,w,r,n,effort,edit,⟨stream,tape,second⟩,reached,gap,bill⟩ := x.post.taped_budget ex legal run paid
  rw [←edit.lowColumn,←edit.highColumn] at gap
  let slice : RepairSlice x := ⟨i,j,sl,a,b,w,r,n,edit⟩
  exact ⟨⟨clip,slice,array,effort,stream⟩,⟨clip.extents rep.marks legal,guards,entries⟩,fringe,reached,gap,tape,second,bill⟩

end Direct

end DCH.Merger.Physical.PaperReplace
