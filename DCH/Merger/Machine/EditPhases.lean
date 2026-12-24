module

public import DCH.Merger.Machine.LivePath
import Mathlib.Tactic

/-! Verified effects of the concrete registration, splicing, retirement,
renewal and publication entries. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PhaseCode
open PointerMachine AllocationPhase FingerTree.Code FingerTree.Code.Flow Link SharedHandle
open scoped Classical

theorem loop {g : Bool} {P : Fragment} (r z : Fin 10) (ok : Pass g P.code) : Pass g (P.repeatUntil r z).code := by
  intro i;refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · change allowed _ (Fragment.repeatCode P r z (left P.length j))=_;rw [Fragment.guard_code];split <;> rfl
  · change allowed _ (Fragment.repeatCode P r z (right 2 j))=_;rw [Fragment.body_code]
    have h := ok j;cases e : P.code j <;> first | rfl | simpa [e,allowed,rename] using h

theorem discovery (d : Bool) : Pass true (Discovery.program d).code := by
  apply composition _ (composition _ (composition _ (composition _ _)))
  · exact straight (by cases d <;> rfl)
  · apply flow Partners.blocks;intro i;fin_cases i <;> rfl
  · exact straight rfl
  · apply loop;apply composition _ (composition _ _)
    · exact straight rfl
    · apply flow (Register.blocks d);intro i;cases d <;> fin_cases i <;> rfl
    · exact straight rfl
  · exact straight rfl

theorem splice (d g : Bool) : Pass g (TwoSource.spliceF d).code := by
  apply seq _ (seq _ _ (seq _ (seq _ _ _) _)) _ <;> apply flow <;> intro i <;> cases d <;> fin_cases i <;> rfl

theorem retire (d : Bool) : Pass false (Retire.fragment d).code := by
  apply flow (Retire.blocks d);intro i;cases d <;> fin_cases i <;> rfl

theorem retained (d : Bool) : Pass false (Retained.program d).code := by
  apply composition _ (composition _ (composition _ (composition _ (composition _ _))))
  · apply flow (SharedHandle.protect d);intro i;cases d <;> fin_cases i <;> rfl
  · exact straight (by cases d <;> rfl)
  · apply flow Rebase.blocks;intro i;fin_cases i <;> rfl
  · exact straight rfl
  · apply flow SharedHandle.reconcile;intro i;fin_cases i <;> rfl
  · exact straight rfl

theorem sharedExit : Pass true TwoSource.SharedExit.code := by
  have tails : Pass true TwoSource.SharedExit.tails := either publish (fun _ => rfl)
  intro i;refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [TwoSource.SharedExit.code,allowed]
  · simp [TwoSource.SharedExit.code,renamed,tails j]

end DCH.Merger.Physical.PhaseCode
