module

public import DCH.Merger.Machine.ReplaceDirectQuietEntry

import Mathlib.Tactic

/-! The unchanged finite event set requires no interval publications. The bridge program still performs every public repair and returns the new locator chain. -/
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

structure QuietFrame (x : Opened s u p L) (img : SourceImage (I.replace d p L))
    (res : CallResult (BlankState d)) (csp : ℕ) : Prop where
  frame : Preserved x.post x.v x.room s.dir s.addr (publicAt s.addr) img.heap img.es img.addr
  heap : img.heap=res.state.heap
  base : img.links
  eqs : img.cache
  cells : ∀g,cells g img.A img.B=x.post.chain g
  report : res.output=(I.report (I.replace d p L)).map (locate img.es)
  cost : res.time+repairPotential (I.replace d p L) (origSel_) csp≤
    blankWork d L.length+repairPotential I (origSel_) csp+repairConstant csp*(1+L.length+res.output.length)
  peak : res.peak≤max (openPeak s.heap L.length) (x.v.size+4+res.output.length)
  space : s.heap.keys.card≤footprintBound I → img.heap.keys.card≤footprintBound (I.replace d p L)

theorem Open.quiet_slots (step : entry_) (rep : rep_) (out : public_)
    (gp : GeneralPosition (J).points) (ex : exclusive (J)) :
    EqualityFields img.heap x.room (survivingSlots I s.slots) (fun g =>
      cells g (x.post.chain false) (x.post.chain true)) := by
  obtain ⟨_,_,bridge⟩ := out.renewed
  obtain ⟨entry⟩ := step.entry
  have base := rep.bridge
  unfold SourceImage.links at base
  intro g z m j
  have mem : z.point∈(J).side g :=
    (bridge.source_points g) ▸ List.mem_map_of_mem (f:=Cell.point) m
  have point := source_point (List.mem_toFinset.mpr mem)
  rw [out.frame.slots _ point _ (by cases g <;> cases j <;> decide)]
  unfold survivingSlots
  split
  next h =>
    obtain ⟨q,mq,same⟩ := kept_side_cell base mem h gp ex
    have prev := rep.eqs g q mq j
    rw [same] at prev
    exact entry.readRoom _ (base.coordinates.mpr h) true _ (by cases g <;> cases j <;> decide) _ prev
  next h =>
    exact (entry.newRooms _ (x.post.coord_of_point point) (fun m => h (base.coordinates.mp m))).2 _
      (by cases g <;> cases j <;> decide)

end Direct

end DCH.Merger.Physical.PaperReplace
