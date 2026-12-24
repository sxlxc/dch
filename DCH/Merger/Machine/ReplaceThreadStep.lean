module

public import DCH.Merger.Machine.ReplaceSpineProject

/-! Update the search list carried by an indexed archive. Both shortcut installations preserve their exact cell sequence. -/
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

def IndexedArchive.threaded {X Y : Finset Point} {table : CandidateTable X} {other : CandidateTable Y}
    {K : Finset Shortcut} (a : IndexedArchive table other K) (g : ReversePatch.Links.Store) :=
  Spine.Resident g a.forward a.reverse

def IndexedArchive.threadCredit {X Y : Finset Point} {table : CandidateTable X} {other : CandidateTable Y}
    {K : Finset Shortcut} (a : IndexedArchive table other K) :=
  Spine.credit a.forward a.reverse

def IndexedArchive.threadSize {X Y : Finset Point} {table : CandidateTable X} {other : CandidateTable Y}
    {K : Finset Shortcut} (a : IndexedArchive table other K) :=
  ReversePatch.count a.forward a.reverse

theorem RepairTrace.BothConnected.threads
    (link : r.BothConnected edge tags store fixed sweep a updated)
    (held : Spine.Resident g r.slice.forward r.slice.reverse) :
    a.threaded g ∧ a.threadCredit=Spine.credit r.slice.forward r.slice.reverse := by
  obtain ⟨prev,old,now,same,rfl⟩ := link.2.2.1
  obtain ⟨_,_,blocks,_,_,_,_,_,_,_,_,_,slots⟩ := old
  have codes := same.codes
  rw [blocks] at codes
  exact Spine.carry (fwd:=prev.forward) (opp:=now) held slots codes

theorem RepairTrace.ReverseStep.threads
    (step : r.ReverseStep store fixed sweep N)
    (link : r.BothConnected edge tags store fixed sweep a updated)
    (run : r.Runs handle lo hi reuse) (resident : u.Resident s)
    (checked : r.Checked lo hi csp) (legal : LegalReplace I d p L)
    {guide : Stations.Guide} (mode : u.search=some guide)
    (contact : SourceFace.Covered V u.G lo.1 hi.1)
    (initial : (u.archive edge).threaded g) :
    ∃h time, r.UpdateThreads lo hi g h time ∧ a.threaded h ∧
      time+a.threadCredit≤(u.archive edge).threadCredit+22368*r.allowance+8592*L.length+4114148 := by
  obtain ⟨h,work,update,post,paid⟩ := step.linked run checked legal mode contact resident initial
  obtain ⟨installed,credit⟩ := link.threads post
  refine ⟨h,work,update,installed,?_⟩
  rw [credit]
  exact paid

end DCH.Merger.Physical.PaperReplace
