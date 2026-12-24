module

public import DCH.Merger.Machine.ReplaceSymbolicRules

import Mathlib.Tactic

/-! A native FindBridge test on eight payload rows. Missing neighbors reuse their cursor's payload. The two divider endpoints are retained instead of a quotient. The same machine operation covers all priority tags. -/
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

namespace Search
open BridgeCode (Rules classifier)

abbrev probe := rule classifier
abbrev width := Board.width probe.space 8
def cost := 1+1+probe.work
def machine {F : ℕ} (slot : Fin Tie.width → Fin F) :=
  probe.routine slot BridgeCode.action

def Correct (s : Setting) (rows : Rows) (choice : BridgeMove) :=
  ∀a b l r,(point s ∘ rows)=packet a b l r → ∀U B,
    a.Valid U → b.Valid B → a.point.1<b.point.1 →
      choice=Merger.direction a b ((l.1+r.1)/2)

theorem agrees (rows : Rows) : ∀ᶠ s in (scale.filter : Filter Setting),
    Correct s rows (probe.answer rows) := by
  filter_upwards [probe.specializes rows] with s eq
  intro a b l r data U B va vb lr
  rw [eq,data]
  exact direction a b l r va vb lr

theorem run {F : ℕ} {slot : Fin Tie.width → Fin F} {rows : Rows}
    (m : PointerMachine.Store width F) (ok : Present slot rows m.extra m.heap) :
    ∃t choice,(machine slot).Runs m t cost m.size ∧ t.heap=m.heap ∧ t.extra=m.extra ∧
      t.reg (Board.zero probe.space 8)=.scalar (BridgeCode.action choice) ∧
      ∀ᶠ s in (scale.filter : Filter Setting),Correct s rows choice := by
  obtain ⟨t,exec,heap,kept,ans,_⟩ := probe.run BridgeCode.action m ok
  exact ⟨t,_,exec,heap,kept,ans,agrees rows⟩

/-- All tests on any fixed pool of rows share a single setting, even when
the actual comparisons depend on results of earlier steps. -/
theorem uniform (D : Finset Payload) :
    ∀ᶠ s in (scale.filter : Filter Setting),∀rows : Rows,(∀i,rows i∈D) →
      Correct s rows (probe.answer rows) := by
  have h : ∀ᶠ s in (scale.filter : Filter Setting),∀r : Fin 8 → ↥D,
      Correct s (fun i => (r i).val) (probe.answer (fun i => (r i).val)) :=
    eventually_all.mpr fun _ => agrees _
  filter_upwards [h] with s all rows pool
  exact all (fun i => ⟨rows i,pool i⟩)

end Search
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
