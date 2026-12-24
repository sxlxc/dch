module

public import DCH.Merger.Machine.ReplaceSymbolicLoad

import Mathlib.Tactic

/-! For a comparison of M vertices the setup uses exactly one pointer copy and one field read per scalar. The registers address the actual rows, which can coincide or be in a larger layout. -/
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

def paths (M : ℕ) (slot : Fin Tie.width → Fin F) (i : Fin (size M)) : Binding M F :=
  let ix := (port M).symm i
  .field (.arg ix.1) (slot (Tie.column ix.2))

def Present (slot : Fin Tie.width → Fin F) (rows : Fin M → Payload)
    (regs : Fin M → PointerMachine.Word) (heap : Finmap (fun _ : ℕ => Fin F → PointerMachine.Word)) :=
  ∀i,∃a r,regs i=.ptr a ∧ heap.lookup a=some r ∧
    ∀f,r (slot f)=.scalar ((rows i).word f)

theorem resolved (slot : Fin Tie.width → Fin F) (rows : Fin M → Payload)
    (m : PointerMachine.Store (registers P M) F) (ok : Present slot rows m.extra m.heap) :
    Perturb.Fixed.Stored (tape P) (values rows) (paths M slot) m := by
  intro i
  let r := (port M).symm i
  obtain ⟨a,row,base,lookup,stored⟩ := ok r.1
  change (Binding.field (.arg r.1) (slot (Tie.column r.2))).value m.extra m.heap =
    some (.scalar ((rows r.1).get r.2))
  simp [Binding.value,base,lookup,stored,Payload.read]

theorem marshal_cost (slot : Fin Tie.width → Fin F) (ls : List (Fin (size M))) :
    (Perturb.Fixed.marshal (tape P) (paths M slot) ls).cost=4*ls.length := by
  induction ls with
  | nil => rfl
  | cons i ls ih =>
    simp only [Perturb.Fixed.marshal,Script.cost,ih,paths,Binding.load,List.length_cons]
    omega

def fee := 4*size M+1+(program (tape P)).clock

theorem fee_eq (slot : Fin Tie.width → Fin F) : clock (tape P) (paths M slot)=fee P := by
  rw [clock,marshal_cost,List.length_finRange,fee]

theorem read (slot : Fin Tie.width → Fin F) (rows : Fin M → Payload)
    (m : PointerMachine.Store (registers P M) F) (ok : Present slot rows m.extra m.heap) :
    ∃t,(routine (tape P) (paths M slot)).Runs m t (fee P) m.size ∧
      t.heap=m.heap ∧ t.extra=m.extra ∧
      t.reg (result (tape P) M)=.scalar (encode (compare P rows)) ∧
      ∀ᶠ s in (scale.filter : Filter Setting),HasSign (compare P rows) (evalAt P rows s) := by
  rw [←fee_eq P slot]
  exact load P rows (paths M slot) m (resolved P slot rows m ok)

end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
