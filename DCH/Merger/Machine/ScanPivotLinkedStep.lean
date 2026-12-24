module

public import DCH.Merger.Machine.ScanPivotStoredCall
import Mathlib.Tactic

/-! Substitute the exact linked execution into each branch of the direct merger step. The contact branch replaces the forward clock once. The quiet and retained-point branches keep the resident index unchanged. -/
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


namespace Direct

variable {s : SourceImage I} {u : Slab I d} {reuse : Point→Option ℕ}
  {x : Opened s u p L} {csp handle : ℕ} {slice : RepairSlice x}

open ClipAccess
variable {X Y : Finset Point} {w : Model I d X} {v : Model I d (I.side (!d)).toFinset}
local notation "changes_" => LegalReplace I d p L
local notation "editIn_" => Model.Interior w p lo hi
local notation "contactIn_" => Model.Contact w lo hi
local notation "bases_" => basesOf (SourceImage.A (Model.source w)) (SourceImage.B (Model.source w))


open EqualityIndex.Pivot.Shared.Incremental


/-- Concrete trace with the linked scan clock in place of the recorded
forward work. The same returned state, report, and base trace are kept. -/
inductive LinkedStep (I : Inputs) (d : Bool) (handle : ℕ) (L : List Point)
    (reuse : Point → Option ℕ) (csp before : ℕ) :
    {X : Finset Point} → Model I d X → {Y : Inputs} → CallResult (Model Y d X) → ℕ → ℕ → Prop
  | keep {X : Finset Point} (w : Model I d X) (same : (w.test handle L).ret=true) :
    LinkedStep I d handle L reuse csp before w (w.keep handle L) (w.keep handle L).time before
  | quiet {p lo hi : Point} {v : Model I d (I.side (!d)).toFinset}
      (pivot : (v.read handle).ret=some p) (diff : (v.test handle L).ret=false)
      (packet : (Metered.entry v.source.heap d handle L reuse).ret=
        entryStore (sourceEntry d) (sourceState v.source.heap d) handle L reuse)
      (q : QuietTrace v p L lo hi) (steps : q.Runs handle reuse) (source : Open q.start handle lo hi reuse)
      (bridge : QuietFrame q.start q.image q.call csp) :
    LinkedStep I d handle L reuse csp before v (v.finish handle L reuse q.result)
      (q.time+v.setup handle L reuse) before
  | contact {p lo hi : Point} {v : Model I d (I.side (!d)).toFinset}
      (pivot : (v.read handle).ret=some p) (diff : (v.test handle L).ret=false)
      (packet : (Metered.entry v.source.heap d handle L reuse).ret=
        entryStore (sourceEntry d) (sourceState v.source.heap d) handle L reuse)
      (t : ContactTrace v p L) (steps : t.Runs handle lo hi reuse)
      (phase : t.finish.Checked t.entry.storage handle lo hi reuse csp)
      (cuts : Installed t.write t.finish t.entry.storage v.moving.store.edge v.fixed.store v.fixed.tags
        t.entry.guide.contacts v.fixed.ports) {k after : ℕ}
      (exec : t.Linked k before after) :
    LinkedStep I d handle L reuse csp before v (v.finish handle L reuse (t.result lo hi))
      ((t.result lo hi).time-t.scans.forward+k+v.setup handle L reuse) after

variable {before after work : ℕ} {Z : Inputs} {out : CallResult (Model Z d X)}

theorem LinkedStep.project (exec : LinkedStep I d handle L reuse csp before w out work after) :
    w.Step handle L reuse csp out := by
  cases exec with
  | keep _ same => exact .keep same
  | quiet read diff slots q steps source bridge =>
    exact .splice read diff slots (.inr (.run q steps source bridge))
  | contact read diff slots t steps phase cuts _ =>
    exact .splice read diff slots (.inl (.run t steps phase cuts))

theorem Model.Step.link (step : w.Step handle L reuse csp out) (held : w.Indexed before) :
    ∃work after,LinkedStep I d handle L reuse csp before w out work after ∧
      out.state.Indexed after ∧ work+after≤before+6000*out.time := by
  cases step with
  | keep same => exact ⟨_,_,.keep _ same,held,by omega⟩
  | @splice p left right out pivot diff entry run =>
    rcases run with call|call
    · cases call with
      | run t steps phase cuts =>
        obtain ⟨k,n,done_,ready,paid⟩ := t.linked steps cuts held
        refine ⟨_,_,.contact pivot diff entry t steps phase cuts done_,ready,?_⟩
        have := t.front_le left right
        rw [Model.finish]
        dsimp only
        omega
    · cases call with
      | run q steps source bridge =>
        refine ⟨_,_,.quiet pivot diff entry q steps source bridge,q.indexed held,?_⟩
        simp only [Model.finish,QuietTrace.result]
        omega

def Model.linkedPhi (w : Model I d X) (csp credit : ℕ) := 6000*w.phi csp+credit

theorem Model.Valid.linked (ok : w.Valid) (held : w.Indexed before) (legal : changes_)
    (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (inside : w.InRange p L)
    (policy : ∀q∈L,∀i,reuse q=some i → (bases_).owns I q i) (large : 125≤csp) :
    ∃out : CallResult (Model (J) d X),∃work after,
      LinkedStep I d (w.loc p) L reuse csp before w out work after ∧
      Returned w L csp out ∧ out.state.Indexed after ∧
      work+out.state.linkedPhi csp after ≤
        w.linkedPhi csp before+6000*stepRate csp*(1+L.length+out.output.length) := by
  obtain ⟨out,step⟩ := ok.total legal gp gp' ex ex' inside policy large
  have res := (step.correct ok legal gp gp' ex ex').2
  obtain ⟨work,after,exec,next,paid⟩ := step.link held
  refine ⟨out,work,after,exec,res,next,?_⟩
  unfold linkedPhi
  rw [Nat.mul_assoc 6000]
  have := res.work
  omega

end Direct
end DCH.Merger.Physical.PaperReplace
