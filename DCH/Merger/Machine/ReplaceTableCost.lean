module

public import DCH.Merger.Machine.ReplaceTableCarry
public import DCH.Merger.Machine.ReplacePinCost

/-! Both attachment passes consume the existing redraw outputs.
Charge every buffer traversal and both walks of the fresh spine to
the actual lengths and the two measured redraw costs. -/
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

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
variable {x : Opened s u p L} {r : RepairTrace x} {csp handle : ℕ}
variable {edge : Fields} {tags : Point → EdgeNames}
variable {store : CutStore} {fixed : Point → EdgeNames} {sweep : Sweep} {N : Finset Shortcut}
variable {a : IndexedArchive u.table x.next N} {updated : CutStore} {g h : ReversePatch.Links.Store}

variable {book now : Spine.PinTables} {time : ℕ} {tape : ReversePatch.Tape}
  {newTags newFixed : Point → EdgeNames} {guide : Stations.Guide}


open Stations ClipAccess

def RepairTrace.dualPins (r : RepairTrace x) (edge : Fields) (tags : Point → EdgeNames)
    (store : CutStore) (fixed : Point → EdgeNames) (sweep : Sweep)
    (book : Spine.PinTables) (h : ReversePatch.Links.Store) (tape : ReversePatch.Tape) :
    TimeM ℕ Spine.PinTables := do
  TimeM.tick 8
  let ps ← r.pinRows edge tags
  let qs ← ClipAccess.bands sweep.jobs (x.backDraw store fixed sweep).ret
  book.write h tape ps qs

theorem RepairTrace.pin_cost (box : r.pinBox.middle.length≤6*L.length+52)
    (fit : 14*tape.length≤time) :
    (r.dualPins edge tags store fixed sweep book h tape).time ≤
      4*time+8*((r.frontDraw edge tags).time+(x.backDraw store fixed sweep).time)+504*L.length+4484 := by
  let ps := r.pinRows edge tags
  let qs := ClipAccess.bands sweep.jobs (x.backDraw store fixed sweep).ret
  have left : ps.ret.length≤2*r.pinBox.middle.length+(r.frontDraw edge tags).ret.rows.length+2 :=
    collect_length ..
  have paid : ps.time=36*r.pinBox.middle.length+12*(r.frontDraw edge tags).ret.rows.length+48 := by
    simp [ps,pinRows,collectRows]
  have low := (r.cost_rows edge tags).2
  have high : qs.time+24*qs.ret.length≤8*(x.backDraw store fixed sweep).time := bands_size ..
  have install := book.cost h tape ps.ret qs.ret
  simp only [dualPins,TimeM.time_bind,TimeM.time_tick]
  change 8+(ps.time+(qs.time+(book.write h tape ps.ret qs.ret).time)) ≤ _
  omega

end DCH.Merger.Physical.PaperReplace
