module

public import DCH.Merger.Machine.ReplaceSymbolicOnline
public import DCH.Merger.TieGuardForm

import Mathlib.Tactic

/-! A finite instruction template takes ordinary scalar fields and a fixed pattern of operand kinds. These include changed priorities, both layers of boundary points and unperturbed payloads. -/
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


inductive Operand (N : ℕ) where
  | raw (i j : Fin N)
  | source (i j : Fin N) (l : Level)
  | border (c : Boundary) (l : Level)
  | guard (c : Boundary)
  deriving DecidableEq

def Operand.read (v : Fin N → ℝ) (s : Setting) : Operand N → Point
  | .raw i j => (v i,v j)
  | .source i j l => s.code.send ⟨(v i,v j),l⟩
  | .border c l => s.code.send ⟨c.pick s.outer,l⟩
  | .guard c => c.pick s.inner

def Operand.form (v : Fin N → ℝ) (t : Params) : Operand N → Point
  | .raw i j => (v i,v j)
  | .source i j l => Tie.image t.2.1 ⟨(v i,v j),l⟩
  | .border c l => Tie.image t.2.1 ⟨c.pick (Tie.guards t.1),l⟩
  | .guard c => c.pick (Tie.guards t.2.2)

theorem Operand.value (o : Operand N) (v : Fin N → ℝ) {t : Params} (h : Interprets s t) :
    o.read v s=o.form v t := by
  cases o <;> simp only [read,form,h.1,h.2.1,h.2.2]

theorem Operand.polynomial (o : Operand N) : PairForm Tie.signals (fun v x => o.form v x) := by
  have frame := Follows.refl Tie.signals
  have aux := frame.trans right
  cases o with
  | raw i j => exact ⟨Form.input i,Form.input j⟩
  | source i j l =>
    exact Tie.adjust (p:=fun v _ => (v i,v j)) (aux.trans left) ⟨Form.input i,Form.input j⟩ l
  | border c l => exact Tie.adjust (aux.trans left) (Tie.boundary (frame.trans left) c) l
  | guard c => exact Tie.boundary (aux.trans right) c

def coordinate (p : Point) (y : Bool) := if y then p.2 else p.1

variable {U : Type} (lookup : U → Operand N) (p : MvPolynomial (U × Bool) ℝ)

def predicate (v : Fin N → ℝ) (s : Setting) :=
  MvPolynomial.eval (fun i => coordinate ((lookup i.1).read v s) i.2) p

theorem expand :
    ∃xs : Tape (Fin N),∀v : Fin N → ℝ,∀ᶠ s in (scale.filter : Filter Setting),
      HasSign (test v xs) (predicate lookup p v s) := by
  let t (v : Fin N → ℝ) (x : Params) (i : U × Bool) :=
    coordinate ((lookup i.1).form v x) i.2
  have inputs (i : U × Bool) : Form Tie.signals (fun v x => t v x i) := by
    obtain ⟨j,_|_⟩ := i
    · exact (lookup j).polynomial.x
    · exact (lookup j).polynomial.y
  obtain ⟨xs,ok⟩ := (Form.subst (t:=t) inputs p).compare Tie.signals_ok
  refine ⟨xs,fun v => transfer ?_⟩
  filter_upwards [ok v] with x valid s h
  have eq : (fun i : U × Bool => coordinate ((lookup i.1).read v s) i.2)=t v x := by
    funext i
    rw [Operand.value _ _ h]
  rw [predicate,eq]
  exact valid

end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
