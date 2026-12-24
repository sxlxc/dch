module

public import DCH.Merger.Machine.ReplacePinSource

/-! A successor carries all the links for the next guarded search. The fields refer to the selected guard or equality face in the renewed station store. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts
open ReverseJobs
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}

variable {edge : Fields} {tags : Point → EdgeNames}

variable {store : CutStore} {fixed : Point → EdgeNames} {sweep : Sweep} {N : Finset Shortcut}

open ClipAccess
variable {img : SourceImage (I.replace d p L)} {newTags newFixed : Point → EdgeNames}

variable {a : IndexedArchive u.table x.next N} {updated : CutStore} {initial : Point → EdgeNames}

variable {ports : SourceFace.Slots}

variable {X : Finset Point} {table : CandidateTable X} {other : CandidateTable (I.side d).toFinset}
  {K : Finset Shortcut} {start : ℕ} {selected : Point → ℕ}
  {sta : EdgeTape (UpperChain X) EdgeLabels} {archive : IndexedArchive table other K}

open Stations
variable {book : StationStore} {idx : Seeds}
local notation "oldNames" => Stations.directory d u.selected u.owners u.faces
local notation "nextNames" => Stations.directory d u.selected a.owners a.faces

variable {front : SourceFace.Slots} {call : TimeM ℕ StationStore}

open Set
variable {old now : GuideFields} {stamp : TimeM ℕ GuideFields} {cached : Stations.Guide}
local notation "lc" => Prod.fst (SiteEnd.point (RepairSlice.i (ExecutionBundle.slice r)))
local notation "rc" => Prod.fst (SiteEnd.point (RepairSlice.j (ExecutionBundle.slice r)))

variable {newFront newPorts : SourceFace.Slots}

def IndexedArchive.guide (d : Bool) (archive : IndexedArchive table other K)
    (selected : Point → ℕ) (book : StationStore) (front : SourceFace.Slots) (data : GuideFields) :
    Stations.Guide :=
  ⟨Stations.directory d selected archive.owners archive.faces,book,data.exits,data.pins,front⟩

structure IndexedArchive.Guarded (archive : IndexedArchive table other K) (store : CutStore) (s : SourceImage I)
    (start : ℕ) (selected : Point → ℕ) (tags fixed : Point → EdgeNames) (ports front : SourceFace.Slots)
    (sta : EdgeTape (UpperChain X) EdgeLabels) (idx : Seeds) (book : StationStore)
    (data : GuideFields) : Prop where
  shelled : archive.Shelled (d:=d) store s start selected tags fixed ports front sta idx book
  exits : data.exits.Valid (Stations.directory d selected archive.owners archive.faces) archive.forward
  pins : Pinned archive.forward (Stations.directory d selected archive.owners archive.faces) data.pins

theorem IndexedArchive.Guarded.lookup
    (ok : archive.Guarded (d:=d) store s start selected tags fixed ports front sta idx book old) :
    (archive.guide d selected book front old).Valid archive.forward (cells d s.A s.B)
      (Stations.directory d selected archive.owners archive.faces).atSite :=
  ⟨rfl,ok.shelled.stationed.line,ok.exits,ok.pins,ok.shelled.index⟩

theorem RepairTrace.ForwardStep.renew_guide (step : r.ForwardStep img edge tags handle lo hi reuse csp)
    (link : r.BothConnected edge tags store fixed sweep a updated)
    (written : r.TapeWrites edge tags store fixed sweep a newTags newFixed)
    (stations : r.StationWrites idx a call)
    (was : (u.archive edge).Guarded (d:=d) store s u.start u.selected initial fixed ports front u.sta idx u.book old)
    (next : a.Shelled (d:=d) updated img u.start u.selected newTags newFixed newPorts newFront u.sta idx call.ret)
    (gp : GeneralPosition I.points) (ex : exclusive I)
    (gp' : GeneralPosition (J).points) (ex' : exclusive (J)) :
    ∃stamp,r.PinWrites edge tags idx old call stamp ∧
      a.Guarded (d:=d) updated img u.start u.selected newTags newFixed newPorts newFront u.sta idx call.ret stamp.ret ∧
      stamp.time≤r.guideBudget edge tags := by
  obtain ⟨band,off,short⟩ := step.checked.pin_rows written
  have prior := was.shelled.stationed.ported.tapes.base.main.housed
  obtain ⟨_,ready⟩ := prior.links.ready
  have events : Recorded I u.whole := recorded ready.legal gp ex prior.cuts prior.inner
  have nd := names_unique next.stationed.ported.tapes.base.main.housed gp' ex'
  obtain ⟨fr⟩ := step.checked.fringe
  have same : ∀k,k∈Stations.keys r.slice.edit.old.front ∨ k∈Stations.keys r.slice.edit.old.back →
      Names.dataFor nextNames k=Names.dataFor oldNames k := by
    obtain ⟨tr,run,_,owners,faces⟩ := link.stations.2
    rw [owners,faces]
    exact run.wings events
  obtain ⟨labels,pins,cost⟩ := old.renewed fr step.checked.bracket was.exits was.pins same
    next.stationed.line nd link.same_marks band off
  exact ⟨_,stations.pin_source edge tags old,⟨next,labels,pins⟩,RepairTrace.cost_pins short cost⟩

end DCH.Merger.Physical.PaperReplace
