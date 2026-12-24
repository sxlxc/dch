module

public import DCH.Merger.Machine.ReplaceDirectQuietFrame

import Mathlib.Tactic

/-! Run the public branch with empty crossing queues, retain the marker identities, and establish the live heap bound. -/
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

open ClipAccess
variable {edge : Fields} {ports front : SourceFace.Slots}
local notation "BlankAt" => SourceFace.Blank (SplicePost.view (Opened.post x)) V T (Slab.G u) (Slab.ranges u) lo hi
local notation "entry_" => Open x handle lo hi reuse
local notation "Back" edit:max => Opposite (K:=Slab.K u) (Opened.next x)
  (Sites.bands (SourceFace.Blank.sites edit (Slab.whole u)))
local notation "origSel_" => Sites.selected (Slab.whole u) ∪
  Finset.image PointCertificate.origin (Opposite.selections (Slab.rev u))

variable {res : CallResult (BlankState d)} {img : SourceImage (I.replace d p L)}
local notation "public_" => Preserved (Opened.post x) (Opened.v x) (Opened.room x) (SourceImage.dir s)
  (SourceImage.addr s) (publicAt (SourceImage.addr s)) (SourceImage.heap img)
  (SourceImage.es img) (SourceImage.addr img)
local notation "publicFee_" => repairPotential (J) (origSel_) csp
local notation "oldFee_" => repairPotential I (origSel_) csp

theorem Open.quiet_publish (step : entry_) (rep : rep_)
    (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (edit : BlankAt) (csp : ℕ) :
    ∃res img,blankExec s.heap d handle L reuse res ∧ QuietFrame x img res csp := by
  obtain ⟨entry⟩ := step.entry
  have base := rep.bridge
  unfold SourceImage.links at base
  obtain ⟨_,tab⟩ := base.ready
  have fixed := Presented.finite_fixed edit rep legal gp gp' ex ex'
  have addr : ∀z∈finiteTags I,(publicAt s.addr z.point).addr=s.addr z :=
    fun _ m => congrArg s.addr (finite_as_tag m)
  obtain ⟨res,names,dest,exec,out,report,paid,peak_,balance_⟩ :=
    entry.blank_bridge step.reads.source base legal gone gp gp' ex ex' step.bases step.cleared
      fixed addr (origSel_) csp
  obtain ⟨rays,atlas,bridge⟩ := out.renewed
  let after_ : SourceImage (J) := ⟨res.state.heap,s.root,s.l,s.r,x.post.chain false,x.post.chain true,
    names,x.room,s.dir,dest,rays,atlas,survivingSlots I s.slots⟩
  refine ⟨res,after_,exec,out,rfl,bridge,step.quiet_slots (img:=after_) rep out gp' ex',
    fun g => by cases g <;> rfl,?_,paid,peak_,?_⟩
  · apply report.trans
    apply List.map_congr_left
    intro q m
    exact (out.names q (upperVertices_subset _ (mem_upperChain.mp (List.mem_filter.mp m).1))).symm
  · intro bound
    have shape := x.post.source_count tab
    have size := step.stored
    change res.state.heap.keys.card≤footprintBound (J)
    unfold footprintBound at bound ⊢
    omega

theorem QuietFrame.seen (after_ : QuietFrame x img res csp) (rep : rep_)
    (events : Recorded I u.whole) (fixed : finiteTags (J)=finiteTags I) (edit : BlankAt) :
    Spine.Labelled (edit.sites u.whole) cells_.markers (publicAt img.addr) := by
  have same : crossingPoints (edit.sites u.whole)=crossingPoints u.whole := by
    simp only [crossingPoints,edit.records,List.filterMap_cons,List.filterMap_map,
      Function.comp_def,edit.key]
  intro q m
  rw [same] at m
  rw [edit.point,rep.seen q m]
  have found := recorded_crossing events q m
  have now : finiteTag q∈finiteTags (J) := by
    rw [fixed]
    exact found
  exact (after_.frame.frame.event _ now).1

end Direct

end DCH.Merger.Physical.PaperReplace
