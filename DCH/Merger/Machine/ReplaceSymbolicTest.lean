module

public import DCH.Merger.Machine.ReplaceSymbolicBoard

import Mathlib.Tactic

/-! An internal node of a polynomial decision tree. The branch condition compares the scalar sign code with zero while preserving both the caller's arguments and the heap. -/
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

namespace Board
open RegisterMap
variable {W k : ℕ}


variable {slot : Fin Tie.width → Fin F} {rows : Fin M → Payload}
  {m : PointerMachine.Store (width W M) F}

def Ready (slot : Fin Tie.width → Fin F) (rows : Fin M → Payload)
    (m : PointerMachine.Store (width W M) F) :=
  Present slot rows m.extra m.heap ∧ m.reg (zero W M)=.scalar 0


def positive (rows : Fin M → Payload) := decide (compare P rows=.gt)

theorem positive_correct (rows : Fin M → Payload) :
    ∀ᶠ s in (scale.filter : Filter Setting),positive P rows=decide (0<evalAt P rows s) := by
  filter_upwards [compare_correct P rows] with s h
  unfold positive
  cases e : compare P rows <;> rw [e] at h <;> simp only [HasSign] at h
  · simp [h.not_gt]
  · simp [h]
  · simp [h]

def evaluate (slot : Fin Tie.width → Fin F) (h : file (tape P)≤W) :
    Routine (width W M) F :=
  RegisterMap.program (routine (tape P) (paths M slot)) (shift M h)

def condition (h : file (tape P)≤W) : Comparison (width W M) :=
  .less (zero W M) (shift M h (result (tape P) M))

theorem evaluate_exec (h : file (tape P)≤W) (ok : Ready slot rows m) :
    ∃t,(evaluate P slot h).Runs m t (fee P) m.size ∧ t.heap=m.heap ∧ t.extra=m.extra ∧
      Ready slot rows t ∧ (condition P h).target t=some (positive P rows) := by
  let input := RegisterMap.gather (shift M h) m
  have args : input.extra=m.extra := arguments h m
  have given : Present slot rows input.extra input.heap := by rw [args];exact ok.1
  obtain ⟨u,exec,heap,regs,sign,_⟩ := Online.read P slot rows input given
  let t := RegisterMap.store (shift M h) m.reg u
  have run := RegisterMap.runs _ (shift M h) m.reg exec
  unfold input at run
  rw [RegisterMap.store_gather] at run
  obtain ⟨saved,z⟩ := preserve h m u
  have same : t.extra=m.extra := saved.trans (regs.trans args)
  have kept : t.heap=m.heap := heap
  have null : t.reg (zero W M)=.scalar 0 := z.trans ok.2
  have output : t.reg (shift M h (result (tape P) M))=.scalar (encode (compare P rows)) :=
    (RegisterMap.inside ..).trans sign
  refine ⟨t,run,kept,same,⟨?_,null⟩,?_⟩
  · rw [same,kept]
    exact ok.1
  · simp only [condition,Comparison.target,null,output,positive]
    cases compare P rows <;> norm_num [Perturb.Sparse.Physical.encode]

end Board
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
