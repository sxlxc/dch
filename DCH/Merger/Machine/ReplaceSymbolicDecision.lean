module

public import DCH.Merger.Machine.ReplaceSymbolicTest

import Mathlib.Tactic

/-! Finite decision trees of field comparisons. The register bound uses the maximum scratch demand and the clock includes all branching instructions on a longest path. -/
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

open Board
variable {α : Type} {W : ℕ} {slot : Fin Tie.width → Fin F} {rows : Fin M → Payload}
  {m : PointerMachine.Store (Board.width W M) F}


inductive Decision (M : ℕ) (α : Type)
  | done (choice : α)
  | branch (test : MvPolynomial (Fin M × Bool) ℝ) (yes no : Decision M α)

namespace Decision

def answer (rows : Fin M → Payload) : Decision M α → α
  | .done a => a
  | .branch p y n => if positive p rows then y.answer rows else n.answer rows

def value (v : Fin M → Point) : Decision M α → α
  | .done a => a
  | .branch p y n =>
    if 0<MvPolynomial.eval (fun i => coordinate (v i.1) i.2) p then y.value v else n.value v

theorem specializes (q : Decision M α) (rows : Fin M → Payload) :
    ∀ᶠ s in (scale.filter : Filter Setting),q.answer rows=q.value (point s ∘ rows) := by
  induction q with
  | done => exact Eventually.of_forall fun _ => rfl
  | branch p y n iy ino =>
    filter_upwards [positive_correct p rows,iy,ino] with s pos a b
    rw [answer,value,pos,a,b]
    apply if_congr _ rfl rfl
    exact decide_eq_true_iff

def space : Decision M α → ℕ
  | .done _ => 0
  | .branch p y n => max (file (tape p)) (max y.space n.space)

def work : Decision M α → ℕ
  | .done _ => 1
  | .branch p y n => fee p+1+(max y.work n.work+1)

def compile (slot : Fin Tie.width → Fin F) (tag : α → ℝ) :
    (q : Decision M α) → q.space≤W → Routine (Board.width W M) F
  | .done a,_ => (Assignment.constant (tag a) (zero W M)).routine F
  | .branch p y n,h =>
    let c := (max_le_iff.mp h).1
    let d := max_le_iff.mp (max_le_iff.mp h).2
    Routine.seq (zero W M) (evaluate p slot c)
      (Routine.branch (condition p c) (compile slot tag y d.1) (compile slot tag n d.2))

end Decision
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
