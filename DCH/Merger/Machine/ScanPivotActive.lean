module

public import DCH.Merger.Machine.ScanPivotSelect
import Mathlib.Tactic

/-! Use the exact direct selection and result-packing instruction on the same state as the measured linked trace. The initial descriptor permits either branch, and a continuing descriptor permits edits on that side. -/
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


def Active.Available (a : Active I) (d : Bool) (before : ℕ) :=
  ∃X w t n,Select a d (X:=X) w t ∧ w.Indexed n ∧ n≤before

inductive Active.Linked (a : Active I) (d : Bool) (handle : ℕ) (L : List Point)
    (reuse : Point → Option ℕ) (csp before : ℕ) : {U : Inputs} → CallResult (Active U) → ℕ → ℕ → Prop
  | run {U : Inputs} {X : Finset Point} {w : Model I d X} {t n work after : ℕ}
      {ans : CallResult (Model U d X)}
      (sel : Select a d w t) (ready : w.Indexed n) (funded : n≤before)
      (step : LinkedStep I d handle L reuse csp n w ans work after) :
      Active.Linked a d handle L reuse csp before (combine a t ans) (t+work+8) after

variable {a : Active I} {U : Inputs} {r : CallResult (Active U)} {before after k : ℕ}

theorem Active.Linked.project (run : a.Linked d handle L reuse csp before r k after) :
    Replace a d handle L reuse csp r := by
  cases run with
  | run sel _ _ step => exact .run sel step.project

def Active.Holds (a : Active I) (d : Bool) (credit : ℕ) :=
  a.side=d ∧ a.model.Indexed credit

theorem Active.Holds.available (held : a.Holds d before) : a.Available d before := by
  obtain ⟨rfl,book⟩ := held
  exact ⟨_,_,_,before,.same,book,le_rfl⟩

theorem Active.Valid.linked (ok : a.Valid) (ready : a.Available d before)
    (legal : changes_) (gp : GeneralPosition I.points) (gp' : GeneralPosition (J).points)
    (ex : exclusive I) (ex' : exclusive (J)) (inside : Startup.Inside I d p L)
    (policy : ∀q∈L,∀i,reuse q=some i → (basesOf a.source.A a.source.B).owns I q i) (large : 125≤csp) :
    ∃r : CallResult (Active (J)),∃k n,a.Linked d (a.loc p) L reuse csp before r k n ∧
      r.state.Holds d n ∧ k+n≤before+6000*r.time := by
  obtain ⟨A,u,t,n,sel,held,small⟩ := ready
  obtain ⟨valid,heap,same,_,_⟩ := sel.correct ok
  rw [←heap] at policy
  obtain ⟨ans,run⟩ := valid.total legal gp gp' ex ex' (valid.in_range inside) policy large
  rw [same] at run
  obtain ⟨work,after,exec,next,paid⟩ := run.link held
  exact ⟨combine a t ans,_,_,.run sel held small exec,⟨rfl,next⟩,by dsimp [combine];omega⟩

end Direct
end DCH.Merger.Physical.PaperReplace
