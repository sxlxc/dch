module

public import DCH.Merger.Machine.ReplacePinRows

/-! The start pointer is the low port already produced during station renewal. Charge eight units for forwarding it. Both input lengths are bounded by actual paid traversals on the same trace. -/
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

def RepairTrace.writePins (r : RepairTrace x) (edge : Fields) (tags : Point → EdgeNames)
    (old : GuideFields) (book : StationStore) (start : ℕ) : TimeM ℕ GuideFields := do
  TimeM.tick 8
  let ps ← r.pinRows edge tags
  old.write book start r.slice.edit.window.live.scanRows ps

def RepairTrace.guideBudget (r : RepairTrace x) (edge : Fields) (tags : Point → EdgeNames) :=
  480*L.length+4320+4*(r.forwardCall edge tags).time+2*(r.frontDraw edge tags).time

theorem RepairTrace.cost_rows (r : RepairTrace x) (edge : Fields) (tags : Point → EdgeNames) :
    16*r.slice.edit.window.live.records.length≤(r.forwardCall edge tags).time ∧
      32*(r.frontDraw edge tags).ret.rows.length≤(r.frontDraw edge tags).time := by
  have draw : 16*r.frontJob.buf.middle.length+32*(r.frontDraw edge tags).ret.rows.length+42≤
      (r.frontDraw edge tags).time :=
    redrawAt_size x.v.heap (headers s.l s.r d) tags r.frontJob _ _
  refine ⟨?_,by omega⟩
  simp only [forwardCall,onHeap,TimeM.time_bind,(MarkerRead.narrow_run ..).2,Sites.scan_size]
  omega

theorem RepairTrace.cost_pins (box : r.pinBox.middle.length≤6*L.length+52)
    (cost : (old.write book start r.slice.edit.window.live.scanRows (r.pinRows edge tags).ret).time≤
      50*r.slice.edit.window.live.records.length+22*(r.pinRows edge tags).ret.length+45) :
    (r.writePins edge tags old book start).time≤r.guideBudget edge tags := by
  have len : (r.pinRows edge tags).ret.length≤
      2*r.pinBox.middle.length+(r.frontDraw edge tags).ret.rows.length+2 := collect_length ..
  have charge : (r.pinRows edge tags).time=
      36*r.pinBox.middle.length+12*(r.frontDraw edge tags).ret.rows.length+48 := by
    simp [pinRows,collectRows]
  obtain ⟨first_,last_⟩ := r.cost_rows edge tags
  simp only [writePins,guideBudget,TimeM.time_bind,TimeM.time_tick]
  omega

end DCH.Merger.Physical.PaperReplace
