module

public import DCH.Merger.Machine.ReplacePairedArchive

/-! Combine both patches on one reached image. The reverse renewal retains the splitter sequence and recovers the crossings at both slab endpoints as well as all interior meetings. -/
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

variable {img : SourceImage (I.replace d p L)}

def IndexedArchive.reserve {X Y : Finset Point} {table : CandidateTable X} {other : CandidateTable Y}
    {K : Finset Shortcut} (a : IndexedArchive table other K) (csp : ℕ) :=
  archivePotential X Y a.forward.selected (a.reverse.selections.image PointCertificate.origin)
    a.forward.energy a.reverse.energy csp

def RepairTrace.reserve (r : RepairTrace x) (csp : ℕ) :=
  archivePotential S T r.slice.forward.selected (r.slice.reverse.selections.image PointCertificate.origin)
    r.slice.forward.energy r.slice.reverse.energy csp

noncomputable def RepairTrace.BothConnected (r : RepairTrace x) (edge : Fields) (tags : Point → EdgeNames)
    (store : CutStore) (fixed : Point → EdgeNames) (sweep : Sweep)
    (after_ : IndexedArchive u.table x.next N) (updated : CutStore) : Prop :=
  let result := (x.sweepCall store fixed sweep).ret
  Applied store.ranges result.1 updated.ranges ∧ updated.edge=result.2 ∧
  (∃a : IndexedArchive u.table x.next u.K,r.Connected edge tags a ∧
    ∃now : Opposite (K:=N) x.next a.forward.bands,Preserves.SameReverse a.reverse now ∧ after_=a.withBack now) ∧
  after_.volume=ArchiveSpace.volume r.slice.forward r.slice.reverse ∧
  ∀c,after_.paired (J) d c=r.pairedPhi c ∧ after_.reserve c=r.reserve c

theorem RepairTrace.ForwardStep.paired_successor
    (step : r.ForwardStep img edge tags handle lo hi reuse csp)
    (back : r.ReverseStep store fixed sweep N) (legal : LegalReplace I d p L)
    (resident : u.Resident s) :
    ∃(a : IndexedArchive u.table x.next N) (updated : CutStore),
      r.BothConnected edge tags store fixed sweep a updated ∧
      a.PairedRep (d:=d) updated img u.start u.selected := by
  obtain ⟨a,linked,front,was,energyF,energyR,origins,lowPoint,highPoint⟩ := step.prepared
  obtain ⟨fr⟩ := step.checked.fringe
  obtain ⟨rows,applied,ready⟩ := back.finish step.checked legal
  have ends := linked.2.2.2.1
  have sub : endMarks a.reverse.ends⊆fields r.slice.reverse.selections r.slice.reverse.crossings := by
    rw [ends,r.slice.reverse.marker_fields]
  obtain ⟨now,same⟩ := ready.toPreserves.renew a.reverse sub
  have markers : fields now.selections now.crossings=fields r.slice.reverse.selections r.slice.reverse.crossings := by
    rw [←now.marker_fields,same.marked,ends,r.slice.reverse.marker_fields]
  have volume : (a.withBack now).volume=ArchiveSpace.volume r.slice.forward r.slice.reverse :=
    same.space.trans linked.2.2.2.2.2.2.2.1
  let out : CutStore := ⟨rows,(x.sweepCall store fixed sweep).ret.2⟩
  refine ⟨a.withBack now,out,⟨applied,rfl,⟨a,linked,now,same,rfl⟩,volume,?_⟩,?_⟩
  · intro c
    have names : a.reverse.selections=r.slice.reverse.selections := by rw [Opposite.selections,ends];rfl
    simp only [IndexedArchive.paired,IndexedArchive.withBack,origins,same.origins,names,energyF,
      same.energy,energyR,RepairTrace.pairedPhi,IndexedArchive.reserve,RepairTrace.reserve,and_self]
  · apply IndexedArchive.withBack_rep front now fr.gp fr.dis
      ⟨fun k m => (ready.active k m).1,ready.index,ready.incidences⟩ ready.cuts
    · rw [markers]
      exact reverse_spacing was ready.spacing
    · intro e
      rw [lowPoint,highPoint]
      exact crossing_range fr step.checked.bracket step.checked.bill.low step.checked.bill.high
        resident.spacing.crossings (was.original e)

end DCH.Merger.Physical.PaperReplace
