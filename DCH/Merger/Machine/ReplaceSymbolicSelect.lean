module

public import DCH.Merger.Machine.ReplaceSymbolicDecision

import Mathlib.Tactic

/-! Costed execution of an entire decision tree. All branches use the same register layout. Only the branch selected by the actual comparison is executed. -/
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


namespace Decision
variable (tag : α → ℝ)

theorem exec (q : Decision M α) (room : q.space≤W) (ready : Ready slot rows m) :
    ∃t,(q.compile slot tag room).Runs m t q.work m.size ∧ t.heap=m.heap ∧
      t.extra=m.extra ∧ t.reg (zero W M)=.scalar (tag (q.answer rows)) := by
  induction q generalizing m with
  | done a =>
    exact ⟨m.put (zero W M) (.scalar (tag a)),
      Assignment.runs (a:=.constant (tag a) (zero W M)) rfl,rfl,put_zero ..,
        by simp [answer,PointerMachine.Store.put]⟩
  | branch p y n iy ino =>
    have caps := max_le_iff.mp room
    obtain ⟨hy,hn⟩ := max_le_iff.mp caps.2
    obtain ⟨u,exec,heap,args,ok,test⟩ := evaluate_exec p caps.1 ready
    have step : ∃t,(if positive p rows then y.compile slot tag hy else n.compile slot tag hn).Runs
        u t (max y.work n.work) u.size ∧ t.heap=u.heap ∧ t.extra=u.extra ∧
          t.reg (zero W M)=.scalar (tag ((branch p y n).answer rows)) := by
      rw [answer]
      cases positive p rows
      · obtain ⟨t,run,ht,kt,out⟩ := ino hn ok
        exact ⟨t,run.mono (le_max_right ..) le_rfl,ht,kt,out⟩
      · obtain ⟨t,run,ht,kt,out⟩ := iy hy ok
        exact ⟨t,run.mono (le_max_left ..) le_rfl,ht,kt,out⟩
    obtain ⟨t,run,ht,kt,out⟩ := step
    have comp := Routine.seq_runs (zero W M) exec (Routine.branch_runs test run)
    have same : u.size=m.size := by simp [PointerMachine.Store.size,heap]
    rw [same,max_self,max_self] at comp
    exact ⟨t,comp,ht.trans heap,kt.trans args,out⟩

def routine (slot : Fin Tie.width → Fin F) (tag : α → ℝ) (q : Decision M α) :
    Routine (Board.width q.space M) F :=
  let z := zero q.space M
  Routine.seq z ((Assignment.constant 0 z).routine F) (q.compile slot tag le_rfl)

theorem run (q : Decision M α) (s : PointerMachine.Store (Board.width q.space M) F)
    (ok : Present slot rows s.extra s.heap) :
    ∃t,(q.routine slot tag).Runs s t (1+1+q.work) s.size ∧ t.heap=s.heap ∧ t.extra=s.extra ∧
      t.reg (zero q.space M)=.scalar (tag (q.answer rows)) ∧
      ∀ᶠ u in (scale.filter : Filter Setting),q.answer rows=q.value (point u ∘ rows) := by
  let z := zero q.space M
  let u := s.put z (.scalar 0)
  have ready : Ready slot rows u := by
    refine ⟨?_,by simp [u,z,PointerMachine.Store.put]⟩
    rw [show u.extra=s.extra from put_zero ..]
    exact ok
  obtain ⟨t,body,heap,args,out⟩ := q.exec tag le_rfl ready
  have call := Routine.seq_runs z (Assignment.runs (s:=s) (a:=.constant 0 z) rfl) body
  have sz : u.size=s.size := rfl
  rw [sz,max_self] at call
  exact ⟨t,call,heap,args.trans (put_zero ..),out,q.specializes rows⟩

end Decision
end Online

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
