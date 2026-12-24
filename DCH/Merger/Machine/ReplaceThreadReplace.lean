module

public import DCH.Merger.Machine.ReplaceThreadState

/-! Run the list update on the exact output of Replace, including the reused bases and the time and peak of reclamation. -/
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


open Reclaim
namespace Threaded

variable {reuse : Point→Option ℕ} {csp handle : ℕ}
variable {g h : ReversePatch.Links.Store} {time : ℕ}

variable {X : Finset Point} {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}
  {tr : Cabinet.Trace f₀ p L} {silent : Cabinet.BlankTrace f₀ p L lo hi}

variable {Y : Inputs} {w : Depot I d X} {b : CallResult (Depot Y d X)}
  {index : FieldsAt} {lost : List Row} {issued : List Bundle}


namespace Model
variable {s : Model I d X}

theorem Valid.replace_using (ok : s.Valid) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (range : s.base.cabinet.InRange p L)
    (policy : ∀q∈L,∀i,reuse q=some i →
      (basesOf s.base.cabinet.image.A s.base.cabinet.image.B).owns I q i)
    (large : 125≤csp) :
    ∃ret : CallResult (Model (J) d X),
      Run s (s.loc.locate p) L reuse csp ret ∧ Post s L csp ret := by
  obtain ⟨ret,step,done_⟩ :=
    ok.base.replace_both ok.boundaries legal gp gp' ex ex' range policy large
  obtain ⟨h,now,next,fresh,time,actual,credit⟩ := follow ok.base ok.held ok.attached
    ok.labelled ok.cached ok.boundaries legal gp ex gp' ex' step done_.certificate
  exact ⟨s.pack ret h now next fresh time,⟨ret,h,now,next,fresh,time,actual,rfl⟩,post done_ credit (ok.live gp ex)⟩

theorem Valid.replace (ok : s.Valid) (legal : LegalReplace I d p L)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (range : s.base.cabinet.InRange p L) :
    ∃ret : CallResult (Model (J) d X),
      Run s (s.loc.locate p) L (fun _ => none) 125 ret ∧ Post s L 125 ret :=
  ok.replace_using legal gp gp' ex ex' range (fun _ _ _ impossible => nomatch impossible) le_rfl

end Model

end Threaded

end DCH.Merger.Physical.PaperReplace
