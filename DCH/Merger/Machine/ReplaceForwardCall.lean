module

public import DCH.Merger.Machine.ReplaceForwardBudget

/-! Run an interior replacement through the edited-side Create Shortcuts call, keeping the same physical result and locator table. The reverse renewal remains separate. -/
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

/-- Charge the initial back pointers once when an ordered extent list
is first represented. Subsequent calls use the fields returned by place. -/
def buildIncidences (old : List CutGuard) := paint some (fun _ => none) old

theorem buildIncidences_correct (old : List CutGuard) (ord : ShortcutGuardScan.Ordered old) :
    Incidences old (buildIncidences old).ret ∧ (buildIncidences old).time=13*old.length+1 := by
  have init : Incidences [] (fun _ => none) := by intro p g;simp
  have ch : Change [] [] old old := ⟨by simp,by simp⟩
  obtain ⟨ok,_⟩ := ch.update List.Pairwise.nil ord init
  exact ⟨ok,paint_cost ..⟩

structure RepairTrace.ForwardStep (r : RepairTrace x) (img : SourceImage (J))
    (edge : Fields) (tags : Point → EdgeNames) (handle : ℕ) (lo hi : Point)
    (reuse : Point → Option ℕ) (csp : ℕ) : Prop where
  runs : r.Runs handle lo hi reuse
  checked : r.Checked lo hi csp
  labels : r.Labels tags
  housed : r.HousedAfter img
  installed : r.slice.edit.Installed r.region r.updatedRanges (r.fwd edge tags).state.2

theorem Slab.Resident.replace_forward (resident : u.Resident s)
    (placement : OwnerLayout I d u.start u.rows u.selected u.owners)
    (inc : Incidences u.ranges edge) (legal : LegalReplace I d p L) (gone : p∉(J).points)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J))
    (inside : u.Repairable p lo hi)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf s.A s.B).owns I q i) (large : 125≤csp) :
    ∃(x : Opened s u p L) (r : RepairTrace x) (img : SourceImage (J)) (tags : Point → EdgeNames),
      let out := r.fwd edge tags
      r.ForwardStep img edge tags (locate s.es p) lo hi reuse csp ∧
      r.loc.Valid (J) ∧ (∀q∈(J).visible,(wideInterface (afterFeed d)).read out.state.1 (r.loc.locate q)=some q) ∧
      out.output=(I.report (J)).map r.loc.locate ∧
      (∀q∈I.visible,q∈(J).visible → r.loc.locate q=locate s.es q) ∧
      (∀q∈I.points,q∈(J).points → locate img.es q=locate s.es q) ∧
      out.time+r.nextPotential csp≤u.nextPotential csp+forwardConstant csp*(1+L.length+out.output.length) ∧
      out.peak≤s.heap.keys.card+forwardPeak csp*(1+I.left.length+I.right.length+L.length) := by
  obtain ⟨x,r,img,run,ok,after_,valid,read_,report,alive,keep,paid,peak⟩ :=
    resident.replace_housed placement legal gone gp gp' ex ex' inside policy large
  obtain ⟨tags,projection⟩ := r.label_projection
  obtain ⟨installed,cost⟩ := ok.forward run resident inc projection
  exact ⟨x,r,img,tags,⟨run,ok,projection,after_,installed⟩,valid,read_,report,alive,keep,
    ok.settle_forward paid cost,ok.scratch_forward peak cost⟩

end DCH.Merger.Physical.PaperReplace
