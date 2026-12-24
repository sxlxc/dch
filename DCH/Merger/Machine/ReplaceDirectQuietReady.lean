module

public import DCH.Merger.Machine.ReplaceDirectQuietPublish

import Mathlib.Tactic

/-! When both contact slots are empty, the certificate keeps its old intervals and markers. Verify the end guards and both spacing conditions on the new inputs. -/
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

theorem Open.quiet_ready (step : entry_) (rep : rep_)
    (gp : GeneralPosition (J).points) (ex : exclusive (J))
    {edit : BlankAt} {back : Back edit} (renew : edit.SameBack u.rev back) : Exchange.Ready (edit.sites u.whole) back := by
  obtain ⟨pos,apart⟩ := input_geometry (J) d gp ex
  rw [fixed_source] at pos apart
  have old := rep.ready.geometry
  have now : Exchange.Geometry S T u.G u.K :=
    ⟨pos,apart,fun k m => (old.front k m).shrink Set.Subset.rfl edit.shrinking,
      fun k m => (old.back k m).shrink edit.shrinking Set.Subset.rfl⟩
  have bounds := step.region.bracket
  refine ⟨Exchange.Braced.anchored rep.ready.boundaries now edit.valid step.region.left
    step.region.right (edit.point u.low) (edit.point u.high) bounds.1 bounds.2,
    edit.forward_spacing u.whole rep.ready.forward,?_⟩
  unfold reverseZone
  rw [edit.discretized,←back.marker_fields,renew.marked,u.rev.marker_fields]
  exact rep.ready.reverse

theorem Open.quiet_lane (step : entry_) (rep : rep_) (edit : BlankAt)
    (v : Switch.Lane) (valid : v.Valid (cells d s.A s.B) V u.G)
    (ranges : v.store.ranges=u.ranges) :
    (Switch.Lane.mk v.store v.tags (x.clearBlank v.ports).ret).Valid (x.post.chain d) T u.G ∧
      (x.clearBlank v.ports).time=8*L.length+9 := by
  obtain ⟨ports,tags,cost⟩ := step.blank_ports rep edit valid.contacts valid.tags
  refine ⟨⟨⟨fun k m => edit.active k m (valid.guard.1 k m),?_,valid.guard.2.2⟩,tags,ports⟩,cost⟩
  rw [ranges]
  exact edit.extents

end Direct

end DCH.Merger.Physical.PaperReplace
