module

public import DCH.Merger.Machine.ReplacePairedSuccessor

/-! An interior replacement through both directions of Create Shortcuts. Initial and final archive representation, link changes, report, retained locators and the potential inequality concern this single costed call. -/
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

theorem Slab.Resident.replace_paired (resident : u.Resident s)
    (placement : OwnerLayout I d u.start u.rows u.selected u.owners)
    (inc : Incidences u.ranges edge) (stored : store.Linked s d u.K fixed)
    (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (inside : u.Repairable p lo hi)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf s.A s.B).owns I q i) (large : 125≤csp) :
    ∃(x : Opened s u p L) (r : RepairTrace x) (img : SourceImage (J)) (tags : Point → EdgeNames)
      (sweep : Sweep) (N : Finset Shortcut) (a : IndexedArchive u.table x.next N) (updated : CutStore),
      let out := r.both edge tags store fixed sweep
      r.ForwardStep img edge tags (locate s.es p) lo hi reuse csp ∧ r.ReverseStep store fixed sweep N ∧
      (u.archive edge).PairedRep (d:=d) store s u.start u.selected ∧
      r.BothConnected edge tags store fixed sweep a updated ∧
      a.PairedRep (d:=d) updated img u.start u.selected ∧ a.volume≤12*((J).left.length+(J).right.length) ∧
      r.loc.Valid (J) ∧ (∀q∈(J).visible,(wideInterface (afterFeed d)).read out.state.1 (r.loc.locate q)=some q) ∧
      out.output=(I.report (J)).map r.loc.locate ∧
      (∀q∈I.visible,q∈(J).visible → r.loc.locate q=locate s.es q) ∧
      (∀q∈I.points,q∈(J).points → locate img.es q=locate s.es q) ∧
      out.time+a.paired (J) d csp≤(u.archive edge).paired I d csp+pairedConstant csp*(1+L.length+out.output.length) ∧
      out.peak≤s.heap.keys.card+pairedPeak csp*(1+I.left.length+I.right.length+L.length) := by
  obtain ⟨x,r,img,tags,step,valid,read_,report,alive,keep,paid,peak⟩ :=
    resident.replace_forward placement inc legal gone gp gp' ex ex' inside policy large
  obtain ⟨sweep,N,back⟩ := step.checked.sweep_exists stored
  obtain ⟨a,updated,connected,next⟩ := step.paired_successor back legal resident
  obtain ⟨volume,value⟩ := connected.2.2.2
  refine ⟨x,r,img,tags,sweep,N,a,updated,step,back,resident.paired placement inc stored,connected,next,
    volume.trans_le step.checked.space,valid,read_,report,alive,keep,?_,back.scratch step.checked resident peak⟩
  rw [(value csp).1]
  exact back.settle step.checked paid

end DCH.Merger.Physical.PaperReplace
