module

public import DCH.Merger.Machine.ReplaceSymbolicOperand

public import DCH.Perturb.FixedCode
import Mathlib.Tactic

/-! The online comparison routine for any fixed polynomial predicate on the operands held in the merger. The finite program, register count and clock are chosen before seeing the operands. It preserves all input registers and does not touch the heap. -/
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


namespace Direct.Symbolic
open Filter
open Specialized (Setting)
open Labelled (Manager)
variable {Y : Inputs}

namespace Online
open Perturb.Fixed
variable {s : Setting} {A : Finset Point}

open Tie (Boundary Level PairForm)
open Perturb (HasSign)
variable {N : ℕ}


open Perturb.Sparse.Physical Perturb.Sparse.Physical.ScalarBank
variable {U : Type} (lookup : U → Operand N) (poly : MvPolynomial (U × Bool) ℝ)

def code := program (expand lookup poly).choose

abbrev registersNeeded :=
  registers (expand lookup poly).choose.length N (code lookup poly).cap

theorem run {F : ℕ} (v : Fin N → ℝ)
    (m : PointerMachine.Store (registersNeeded lookup poly) F) (h : Typed v m) :
    ∃t o,((code lookup poly).routine F).Runs m t (code lookup poly).clock m.size ∧
      t.heap=m.heap ∧ Typed v t ∧
      t.reg (slot N (code lookup poly).cap (tmp (expand lookup poly).choose.length 1))=.scalar (encode o) ∧
      ∀ᶠ s in (scale.filter : Filter Setting),HasSign o (predicate lookup poly v s) := by
  obtain ⟨t,exec,heap,kept,answer⟩ := Perturb.Fixed.run (expand lookup poly).choose v m h
  exact ⟨t,_,exec,heap,kept,answer,(expand lookup poly).choose_spec v⟩

end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
