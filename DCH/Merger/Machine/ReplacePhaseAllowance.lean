module

public import DCH.Merger.Machine.ReplaceStationSuccessor

/-! The two-phase charge also pays for any fixed amount of work per visited or emitted record. Its space bound uses the initial archive size and counts this work as transient space. -/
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

def RepairTrace.allowance (r : RepairTrace x) :=
  1+(r.entry+r.effort+207*r.slice.edit.old.localPart.live.records.length+213*r.slice.edit.window.live.records.length)

def phaseAllowance (csp : ℕ) := 1+214*(175+3*csp+11415+6*(csp+3))+26*207+170*213

theorem RepairTrace.Checked.allowance_cost (ok : r.Checked lo hi csp)
    (link : r.BothConnected edge tags store fixed sweep a updated) (out : ℕ) :
    r.allowance+214*a.reserve csp≤214*(u.archive edge).reserve csp+phaseAllowance csp*(1+L.length+out) := by
  have pay := ok.bill.charge
  rw [(link.2.2.2.2 csp).2]
  have mono := Nat.mul_le_mul_left (phaseAllowance csp) (show 1+L.length≤1+L.length+out by omega)
  apply le_trans _ (Nat.add_le_add_left mono _)
  unfold phaseAllowance allowance
  change r.entry+r.effort+207*r.slice.edit.old.localPart.live.records.length+
    213*r.slice.edit.window.live.records.length+214*r.reserve csp≤
    214*(u.archive edge).reserve csp+214*(phaseFee csp L.length+6*((csp+3)*L.length))+26*207+170*213 at pay
  unfold phaseFee at pay
  ring_nf at pay ⊢
  omega

theorem RepairTrace.Checked.allowance_space (ok : r.Checked lo hi csp) (resident : u.Resident s) :
    r.allowance≤(1+phaseSpace csp)*(1+I.left.length+I.right.length+L.length) := by
  let bound := 1+I.left.length+I.right.length+L.length
  obtain ⟨fr⟩ := ok.fringe
  have count := source_count I d
  have archive := (ArchiveSpace.linear u.whole u.rev fr.oldGP fr.oldDis fr.cuts fr.rev resident.inner csp).2
  have old := archive.trans (Nat.mul_le_mul_left _ (show (S).card+(V).card≤bound by unfold bound;omega))
  have charge := ok.bill.charge
  have cost : r.entry+r.effort+207*r.slice.edit.old.localPart.live.records.length+
      213*r.slice.edit.window.live.records.length≤phaseSpace csp*bound :=
    phase_space (n:=L.length) (by omega) old (by unfold bound;omega) (by unfold bound;omega)
  unfold bound at cost
  rw [Nat.add_mul,Nat.one_mul]
  unfold allowance
  omega

def indexedFee (scale csp : ℕ) := portConstant csp+scale*phaseAllowance csp
def indexedPeak (scale csp : ℕ) := portPeak csp+scale*(1+phaseSpace csp)

def IndexedArchive.indexedPhi {X Y : Finset Point} {tab : CandidateTable X} {t : CandidateTable Y}
    {K : Finset Shortcut} (I : Inputs) (d : Bool) (a : IndexedArchive tab t K) (scale csp : ℕ) :=
  a.portPhi I d csp+scale*(214*a.reserve csp)

theorem phase_charge {work spent old new cost out credit debit len scale : ℕ}
    (primary : work+new≤old+cost*len)
    (secondary : spent+214*debit≤214*credit+out*len) :
    work+scale*spent+(new+scale*(214*debit))≤old+scale*(214*credit)+(cost+scale*out)*len := by
  have more := Nat.mul_le_mul_left scale secondary
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc scale out] at more
  rw [Nat.add_mul]
  omega

end DCH.Merger.Physical.PaperReplace
