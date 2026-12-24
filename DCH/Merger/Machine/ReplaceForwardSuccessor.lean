module

public import DCH.Merger.ForwardSearchRenew

public import DCH.Merger.Machine.ReplaceForwardArchive

/-! Reassemble the forward archive on the reached heap. Publication, lookup fields, row indices, shortcut spacing, credit and space refer to one successor. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {edge : Fields} {tags : Point → EdgeNames}

variable {img : SourceImage (I.replace d p L)}

theorem RepairTrace.ForwardStep.prepared
    (step : r.ForwardStep img edge tags handle lo hi reuse csp) :
    ∃a : IndexedArchive u.table x.next u.K, r.Connected edge tags a ∧
      a.Rep (d:=d) img u.start u.selected ∧
      Historical.Preserves (S) (T) u.G a.G (fields r.slice.forward.certs r.slice.forward.equalities) ∧
      a.forward.energy=r.slice.forward.energy ∧ a.reverse.energy=r.slice.reverse.energy ∧
      a.forward.selected=r.slice.forward.selected ∧
      a.low.point=r.slice.a.point ∧ a.high.point=r.slice.b.point := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,rows,owners,faces,old,reply⟩ := step.housed
  obtain ⟨h⟩ := step.checked.fringe
  have earlier := step.runs.refresh.2.2
  have geo := earlier.geometry
  obtain ⟨left,middle,right,split,_,good⟩ := step.installed.global h step.checked.bracket
    earlier.extents (fun k m => ⟨geo.effective k m,geo.localCut k m⟩)
  let cuts := (r.fwd edge tags).state.2
  let keep := good.toPreserves
  have sub : r.slice.forward.markerSet⊆fields r.slice.forward.certs r.slice.forward.equalities :=
    r.slice.forward.marker_fields.subset
  obtain ⟨rv,blocks,ends,energy⟩ := keep.opposite r.slice.forward sub r.slice.reverse
  let a : IndexedArchive u.table x.next u.K :=
    ⟨wings left right ∪ cuts.1.1.family,_,_,keep.sites r.slice.forward sub,rv,
      left++cuts.1.2++right,cuts.2,rows,owners,faces⟩
  refine ⟨a,⟨⟨left,middle,right,split,rfl,rfl⟩,rfl,blocks,ends,keep.keys _ _,keep.right _,keep.left _,
      keep.volume _ _ blocks,?_,keep.key _,reply,keep,keep.slots _ _⟩,⟨old.reclip keep sub,fun k m => (good.active k m).1,
      good.apart,good.index,good.incidences,keep.forward_spacing _ _ good.spacing⟩,keep,
      keep.energy _ _,energy,keep.origins _ _,keep.point _,keep.point _⟩
  intro c
  have marks : rv.selections=r.slice.reverse.selections := by rw [Opposite.selections,ends]; rfl
  simp only [IndexedArchive.phi,a,keep.origins,marks,keep.energy,energy,RepairTrace.nextPotential]

theorem RepairTrace.ForwardStep.successor
    (step : r.ForwardStep img edge tags handle lo hi reuse csp) :
    ∃a : IndexedArchive u.table x.next u.K, r.Connected edge tags a ∧
      a.Rep (d:=d) img u.start u.selected := by
  obtain ⟨a,linked,rep,_⟩ := step.prepared
  exact ⟨a,linked,rep⟩

end DCH.Merger.Physical.PaperReplace
