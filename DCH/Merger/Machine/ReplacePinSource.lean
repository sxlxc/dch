module

public import DCH.Merger.Machine.ReplacePinCost

/-! The low station address comes from the same request packet used by the station writer. The operation never looks it up by coordinate. -/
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

def RepairTrace.PinWrites (r : RepairTrace x) (edge : Fields) (tags : Point → EdgeNames)
    (idx : Seeds) (old : GuideFields) (call : TimeM ℕ StationStore) (stamp : TimeM ℕ GuideFields) :=
  ∃(src : SourceStream) (replies : List EqualityIndex.Reply) (req : Requests),
    call=Stations.renew idx x.v.heap u.book d src replies ∧ src.gather.ret=some req ∧
    stamp=r.writePins edge tags old call.ret (Stations.address req.low)

theorem RepairTrace.StationWrites.pin_source (written : r.StationWrites idx a call)
    (edge : Fields) (tags : Point → EdgeNames) (old : GuideFields) :
    r.PinWrites edge tags idx old call
      (r.writePins edge tags old call.ret ((oldNames).atSite r.slice.edit.low)) := by
  obtain ⟨array,stream,tr,_,_,_,_,_,run⟩ := written
  obtain ⟨result,_⟩ := gather_packets (guardOf d u.selected u.owners) (publicEvent u.owners)
    u.faces tr.edges stream
  refine ⟨_,_,_,run,result,?_⟩
  have same := congrArg Stations.address ((oldNames).data_eq r.slice.edit.low)
  exact congrArg (r.writePins edge tags old call.ret) same

theorem RepairTrace.BothConnected.same_marks (link : r.BothConnected edge tags store fixed sweep a updated) :
    SameMarks nextNames nextNames r.slice.forward a.forward := by
  have eq := link.stations.1
  obtain ⟨prev,old,now,_,rfl⟩ := link.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,keep,_⟩ := old
  exact SameMarks.reclip keep _ _ r.slice.forward.marker_fields.subset eq

end DCH.Merger.Physical.PaperReplace
