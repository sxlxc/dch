module

public import DCH.Merger.Machine.ReplaceForwardSuccessor

/-! One execution through forward renewal with the same indexed archive predicate and the same potential before and after. -/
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

theorem Slab.Resident.replace_indexed (resident : u.Resident s)
    (placement : OwnerLayout I d u.start u.rows u.selected u.owners)
    (inc : Incidences u.ranges edge) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (inside : u.Repairable p lo hi)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf s.A s.B).owns I q i) (large : 125≤csp) :
    ∃(x : Opened s u p L) (r : RepairTrace x) (img : SourceImage (J)) (tags : Point → EdgeNames)
      (a : IndexedArchive u.table x.next u.K),
      let out := r.fwd edge tags
      r.ForwardStep img edge tags (locate s.es p) lo hi reuse csp ∧
      (u.archive edge).Rep (d:=d) s u.start u.selected ∧ r.Connected edge tags a ∧
      a.Rep (d:=d) img u.start u.selected ∧ a.volume≤12*((J).left.length+(J).right.length) ∧
      r.loc.Valid (J) ∧ (∀q∈(J).visible,(wideInterface (afterFeed d)).read out.state.1 (r.loc.locate q)=some q) ∧
      out.output=(I.report (J)).map r.loc.locate ∧
      (∀q∈I.visible,q∈(J).visible → r.loc.locate q=locate s.es q) ∧
      (∀q∈I.points,q∈(J).points → locate img.es q=locate s.es q) ∧
      out.time+a.phi (J) d csp≤(u.archive edge).phi I d csp+forwardConstant csp*(1+L.length+out.output.length) ∧
      out.peak≤s.heap.keys.card+forwardPeak csp*(1+I.left.length+I.right.length+L.length) := by
  obtain ⟨x,r,img,tags,step,valid,read_,report,alive,keep,paid,peak⟩ :=
    resident.replace_forward placement inc legal gone gp gp' ex ex' inside policy large
  obtain ⟨a,connected,next⟩ := step.successor
  have facts := connected.2.2.2.2.2.2.2
  exact ⟨x,r,img,tags,a,step,resident.indexed placement inc,connected,next,
    facts.1.trans_le step.checked.space,valid,read_,report,alive,keep,by rw [facts.2.1 csp];exact paid,peak⟩

end DCH.Merger.Physical.PaperReplace
