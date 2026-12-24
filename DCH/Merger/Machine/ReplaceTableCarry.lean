module

public import DCH.Merger.Machine.ReplaceThreadStep
public import DCH.Merger.SearchSpinePublish
public import DCH.Merger.Machine.ReplaceTableRead

/-! Both shortcut writes preserve the identities of all surviving
handles and the two sentinel points. This lets the table proof on the
intermediate archive describe the actual installed archive. -/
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


def IndexedArchive.anchored {X Y : Finset Point} {table : CandidateTable X} {other : CandidateTable Y}
    {K : Finset Shortcut} (a : IndexedArchive table other K) (book : Spine.PinTables) :=
  Spine.Anchored a.forward a.reverse book

theorem point_of_owner {X Y : Finset Point} {G H : Finset Shortcut}
    {u : SiteEnd X Y G} {w : SiteEnd X Y H} (key : ownerKey u=ownerKey w) :
    u.point=w.point := by
  cases u <;> cases w <;> simp [ownerKey,SiteEnd.point] at key ⊢ <;> exact key

theorem RepairTrace.BothConnected.thread_data
    (link : r.BothConnected edge tags store fixed sweep a updated) :
    a.forward.slots=r.slice.forward.slots ∧ flat a.reverse.blocks=flat r.slice.reverse.blocks ∧
    a.low.point=r.slice.a.point ∧ a.high.point=r.slice.b.point := by
  obtain ⟨prev,old,act,same,rfl⟩ := link.2.2.1
  obtain ⟨_,_,blocks,_,rows,_,_,_,_,first,_,_,slots⟩ := old
  have codes := same.codes
  rw [blocks] at codes
  have last : ownerKey prev.high=ownerKey r.slice.b := by
    rw [←Spine.terminalKey prev.forward,←Spine.terminalKey r.slice.forward,rows,first]
  exact ⟨slots,ReversePatch.same codes,point_of_owner first,point_of_owner last⟩

theorem RepairTrace.BothConnected.intermediate
    (link : r.BothConnected edge tags store fixed sweep a updated) (held : a.threaded h) :
    Spine.Resident h r.slice.forward r.slice.reverse :=
  Spine.Resident.transfer (ss:=a.forward) (rev:=a.reverse) held
    link.thread_data.1.symm link.thread_data.2.1.symm

theorem RepairTrace.BothConnected.carry_pins
    (link : r.BothConnected edge tags store fixed sweep a updated)
    (cv : Spine.Cover r.slice.forward r.slice.reverse tape)
    (tables : Spine.Seated S T a.G N r.slice.a.point r.slice.b.point tape now) :
    a.anchored now := by
  obtain ⟨slots,back,first,last⟩ := link.thread_data
  have found : Spine.Cover a.forward a.reverse tape := by
    unfold Spine.Cover
    rw [slots,ReversePatch.held,back,first,last]
    exact cv
  apply Spine.Seated.index _ found
  rw [first,last]
  exact tables

end DCH.Merger.Physical.PaperReplace
