module

public import DCH.Merger.Machine.ReplaceSymbolicPayload

public import DCH.Perturb.FixedRecords
import Mathlib.Tactic

/-! A fixed predicate accepts any combination of row tags. Its instruction table reads every input field along the specified address paths and returns a scalar sign. -/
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

open Tie (Field Kind Payload)
variable {M : ℕ}

open Perturb.Sparse.Physical.Template (Binding)
open Perturb.Sparse.Physical (encode)
variable {F A : ℕ} (P : MvPolynomial (Fin M × Bool) ℝ)

def evalAt (rows : Fin M → Payload) (s : Setting) :=
  MvPolynomial.eval (fun i => coordinate (point s (rows i.1)) i.2) P

theorem tapeExists : ∃xs : Tape (Fin (size M)),∀rows : Fin M → Payload,
    ∀ᶠ s in (scale.filter : Filter Setting),HasSign (test (values rows) xs) (evalAt P rows s) := by
  let args (v : Fin (size M) → ℝ) (x : Params) (i : Fin M × Bool) := field v x i.1 i.2
  have ready (i) : Form Tie.signals (fun v x => args v x i) := scalar _ _
  obtain ⟨xs,ok⟩ := (Form.subst (t:=args) ready P).compare Tie.signals_ok
  refine ⟨xs,fun rows => transfer ?_⟩
  filter_upwards [ok (values rows)] with t valid s h
  have eq : args (values rows) t=(fun i : Fin M × Bool => coordinate (point s (rows i.1)) i.2) :=
    funext fun i => field_read rows i.1 i.2 h
  rw [eq] at valid
  exact valid

def tape := (tapeExists P).choose

def compare (rows : Fin M → Payload) := test (values rows) (tape P)

theorem compare_correct (rows : Fin M → Payload) :
    ∀ᶠ s in (scale.filter : Filter Setting),HasSign (compare P rows) (evalAt P rows s) :=
  (tapeExists P).choose_spec rows

abbrev registers (A : ℕ) := file (tape P)+A

theorem load (rows : Fin M → Payload) (paths : Fin (size M) → Binding A F)
    (m : PointerMachine.Store (registers P A) F) (ok : Perturb.Fixed.Stored (tape P) (values rows) paths m) :
    ∃t,(routine (tape P) paths).Runs m t (clock (tape P) paths) m.size ∧
      t.heap=m.heap ∧ t.extra=m.extra ∧
      t.reg (result (tape P) A)=.scalar (encode (compare P rows)) ∧
      ∀ᶠ s in (scale.filter : Filter Setting),HasSign (compare P rows) (evalAt P rows s) := by
  obtain ⟨t,exec,heap,kept,answer⟩ := Perturb.Fixed.call (tape P) (values rows) paths m ok
  exact ⟨t,exec,heap,kept,answer,compare_correct P rows⟩

end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
