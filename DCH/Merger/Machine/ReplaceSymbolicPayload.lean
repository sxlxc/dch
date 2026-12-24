module

public import DCH.Merger.Machine.ReplaceSymbolicArithmetic
public import DCH.Merger.TieField

import Mathlib.Tactic

/-! One fixed set of fields represents all input occurrences and all auxiliary vertices. Each comparison accepts any mixture of these rows, including a demoted occurrence. -/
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

abbrev size (M : ℕ) := Fintype.card (Fin M × Field)
abbrev port (M : ℕ) := Fintype.equivFin (Fin M × Field)

def values (rows : Fin M → Payload) (i : Fin (size M)) : ℝ :=
  let r := (port M).symm i
  (rows r.1).get r.2

theorem values_field (rows : Fin M → Payload) (i : Fin M) (f : Field) :
    values rows (port M (i,f))=(rows i).get f := by
  simp [values]

def choose (i : Fin M) : Kind → Operand (size M)
  | .raw => .raw (port M (i,.inl false)) (port M (i,.inl true))
  | .source l => .source (port M (i,.inl false)) (port M (i,.inl true)) l
  | .border c l => .border c l
  | .guard c => .guard c

def point (s : Setting) (r : Payload) : Point :=
  match r.kind with
  | .raw => r.pt
  | .source l => s.code.send ⟨r.pt,l⟩
  | .border c l => s.code.send ⟨c.pick s.outer,l⟩
  | .guard c => c.pick s.inner

theorem chosen (rows : Fin M → Payload) (i : Fin M) (s : Setting) :
    (choose i (rows i).kind).read (values rows) s=point s (rows i) := by
  unfold point
  cases e : (rows i).kind <;> simp only [choose,Operand.read,values_field,Payload.get]

def field (v : Fin (size M) → ℝ) (t : Params) (i : Fin M) (b : Bool) :=
  ∑k : Kind,v (port M (i,.inr k))*coordinate ((choose i k).form v t) b

theorem scalar (i : Fin M) (b : Bool) :
    Form Tie.signals (fun v t => field v t i b) := by
  unfold field
  apply Tie.scalar_sum (f:=fun k v t => v (port M (i,.inr k))*coordinate ((choose i k).form v t) b)
  intro k
  apply (Form.input _).mul
  cases b
  · exact (choose i k).polynomial.x
  · exact (choose i k).polynomial.y

theorem field_read (rows : Fin M → Payload) (i : Fin M) (b : Bool) {t : Params}
    (h : Interprets s t) :
    field (values rows) t i b=coordinate (point s (rows i)) b := by
  unfold field
  simp only [values_field,Payload.get,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,↓reduceIte]
  rw [←Operand.value _ _ h,chosen]

end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
