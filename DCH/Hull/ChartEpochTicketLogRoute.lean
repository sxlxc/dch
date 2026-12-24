module

public import DCH.Hull.ChartEpochTicketDescend
public import DCH.Hull.ChartSlotArchiveLogProgram
import Mathlib.Tactic

/-! Route the log head through an extra register, leaving all existing ports unchanged. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

open Slot.Primary.Lift Slot.Primary
variable {K : ℕ} {W : Epoch.Registry.Wiring K}
abbrev recordState (s : Memory K 6) (log_ : Word) :=
  s.extend (fun _ : Fin 1 => log_)

namespace Bank
open Grove.Cleanup (ledger RecordCode)
variable (U : Bank W)

def reportRegister : Fin 38 ↪ Fin (9+K+1) where
  toFun := Fin.addCases (m:=37) (n:=1)
    (fun i => Fin.castAdd 1 (U.route (Fin.castAdd 2 i))) (Fin.natAdd (9+K))
  inj' := by
    intro a b
    refine Fin.addCases (m:=37) (n:=1) (fun i => ?_) (fun i => ?_) a <;>
      refine Fin.addCases (m:=37) (n:=1) (fun j => ?_) (fun j => ?_) b <;> simp
    all_goals intro eq; have := congrArg Fin.val eq; simp at this;try omega
    all_goals apply Fin.ext; simp [this]

def callLogged (code : RecordCode) := RegisterMap.program code U.reportRegister

theorem gather_ledger (s : Memory K 6) (w : Word) :
    RegisterMap.gather U.reportRegister (recordState s w)=ledger (desk (U.gather s)) w := by
  unfold RegisterMap.gather recordState ledger
  simp only [Store.extend]
  congr 1
  funext i
  refine Fin.addCases (m:=37) (n:=1) (fun j => ?_) (fun j => ?_) i <;>
    simp [reportRegister,desk,Store.base,gather,RegisterMap.gather]

theorem store_ledger (s : Memory K 6) (old a_ : Word) (out : Desk) :
    RegisterMap.store U.reportRegister (recordState s old).reg (ledger out a_)=
      recordState (U.writeDesk s out) a_ := by
  unfold recordState writeDesk save RegisterMap.store
  simp only [Store.extend]
  congr 1
  funext i
  refine Fin.addCases (m:=9+K) (n:=1) (fun j => ?_) (fun j => ?_) i
  · rw [Fin.addCases_left]
    by_cases inside : ∃l,U.route l=j
    · obtain ⟨l,rfl⟩ := inside
      rw [RegisterMap.inside U.route]
      refine Fin.addCases (m:=37) (n:=2) (fun a => ?_) (fun a => ?_) l
      · have at_ := RegisterMap.inside U.reportRegister
          (recordState s old).reg (ledger out a_).reg (Fin.castAdd 1 a)
        simpa [recordState,ledger,Store.extend,reportRegister] using at_
      · have ne : ∀i,U.reportRegister i≠Fin.castAdd 1 (U.route (Fin.natAdd 37 a)) := by
          intro i
          refine Fin.addCases (m:=37) (n:=1) (fun x => ?_) (fun x => ?_) i <;>
            simp [reportRegister]
          all_goals intro eq; have := congrArg Fin.val eq; simp at this;try omega
        rw [RegisterMap.outside _ _ _ ne]
        simp [gather,Store.extra,RegisterMap.gather]
    · have away : ∀i,U.route i≠j := fun i hi => inside ⟨i,hi⟩
      have ne : ∀i,U.reportRegister i≠Fin.castAdd 1 j := by
        intro i
        refine Fin.addCases (m:=37) (n:=1) (fun x => ?_) (fun x => ?_) i <;>
          simp [reportRegister,away]
        all_goals intro eq; have := congrArg Fin.val eq; simp at this;try omega
      rw [RegisterMap.outside _ _ _ ne,RegisterMap.outside _ _ _ away];simp
  · have at_ := RegisterMap.inside U.reportRegister
      (recordState s old).reg (ledger out a_).reg (Fin.natAdd 37 j)
    simpa [recordState,ledger,Store.extend,reportRegister] using at_

theorem callLogged_runs (code : RecordCode) (s : Memory K 6)
    {out : Desk} {time peak : ℕ} {w a_ : Word}
    (run : code.Runs (ledger (desk (U.gather s)) w) (ledger out a_) time peak) :
    ∃t,(U.callLogged code).Runs (recordState s w) (recordState t a_) time peak ∧
      desk (U.gather t)=out ∧ (U.gather t).reg 37=(U.gather s).reg 37 ∧
      (∀i,(∀l,U.saved l≠i) → t.extra i=s.extra i) := by
  have lifted := RegisterMap.runs code U.reportRegister (recordState s w).reg run
  rw [←U.gather_ledger s w,RegisterMap.store_gather,U.store_ledger] at lifted
  let u := U.gather s
  let full := out.extend (u.extra (R:=37) (K:=2))
  have same : U.gather (U.save s full)=full := RegisterMap.gather_store ..
  refine ⟨U.save s full,lifted,?_,?_,fun i hi => U.save_kept i hi⟩
  · rw [same];exact Store.base_extend _ _
  rw [same]
  change full.reg (Fin.natAdd 37 (0 : Fin 2))=_
  simp only [full,Store.extend,Fin.addCases_right];rfl

end Bank

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
