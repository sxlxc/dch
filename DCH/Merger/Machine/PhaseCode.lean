module

public import DCH.Machine.AllocationPhase
public import DCH.Merger.Machine.TwoSourceCode
import Mathlib.Tactic

/-! Check allocation effects directly on the linked blocks. The proof
works on block offsets before their finite program-counter encoding. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PhaseCode
open PointerMachine AllocationPhase FingerTree.Code FingerTree.Code.Flow Link
open scoped Classical

def Pass (g : Bool) (code : Bytecode n) := ∀i,allowed g (code i)

def opOK (g : Bool) : Op→Bool
  | .allocate _ => g
  | .release _ => !g
  | _ => true

theorem flow {B : Type} [Fintype B] (blocks : B→Block B) (g : Bool) (good : ∀b,(blocks b).ops.all (opOK g)) : Pass g (instruction blocks) := by
  intro i;unfold instruction
  generalize (Fintype.equivFin (Pos blocks)).symm i=p
  obtain ⟨b,j⟩ := p
  unfold codeAt;split
  · rename_i inside
    have h := List.all_eq_true.mp (good b) _ (List.getElem_mem inside)
    generalize eqo : (blocks b).ops[j.val]'inside=o at *
    cases o <;> exact h
  · cases h : (blocks b).jump <;> rfl

theorem renamed (g : Bool) (i : Instruction R F L) (f : L→L') : allowed g (rename f i)=allowed g i := by cases i <;> rfl

theorem either {a : Bytecode A} {b : Bytecode B} {g} (l : Pass g a) (r : Pass g b) : Pass g (Branch.eitherCode a b) := by
  intro i;refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · change allowed _ (Branch.eitherCode a b (left B k))=_;rw [Branch.either_left,renamed];exact l k
  · change allowed _ (Branch.eitherCode a b (right A k))=_;rw [Branch.either_right,renamed];exact r k

theorem switch {a : Bytecode A} {b : Bytecode B} {g} (t : Fin A→Fin B) (l : Pass g a) (r : Pass g b) : Pass g (Branch.switchCode a b t) := by
  intro i;refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · change allowed _ (Branch.switchCode a b t (left B k))=_;rw [Branch.switch_left]
    have pass := l k;cases h : a k <;> first | rfl | simpa [h,allowed,rename] using pass
  · change allowed _ (Branch.switchCode a b t (right A k))=_;rw [Branch.switch_right,renamed];exact r k

theorem seq {a : Bytecode A} {b : Bytecode B} {g} (t : Fin B) (l : Pass g a) (r : Pass g b) : Pass g (thenCode a b t) :=
  switch _ l r

theorem composition {a b : Fragment} {g} (l : Pass g a.code) (r : Pass g b.code) : Pass g (a.seq b).code := seq _ l r

theorem straight {ops : List Op} {g} (ok : ops.all (opOK g)) : Pass g (Fragment.straight ops).code := by
  apply flow (Fragment.straightBlocks ops);intro b;fin_cases b <;> first | exact ok | rfl

open SharedHandle SharedHandle.Creation

private theorem header (d : Bool) : Pass true (Creation.header d).code := by
  apply seq _ (seq _ _ _) _ <;> apply flow <;> intro b <;> cases d <;> fin_cases b <;> rfl

theorem prepare : Pass true Creation.prepare.code := by
  apply composition
  · apply composition (composition (composition (composition _ _) _) _) _
    · exact straight rfl
    · exact header false
    · exact straight rfl
    · exact header true
    · exact straight rfl
  · apply flow SharedHandle.Alignment.blocks;intro b;fin_cases b <;> rfl

theorem scan : Pass true HullRefresh.text_ := by
  apply seq _ (seq _ (seq _ _ (seq _ _ _)) _) _ <;> apply flow <;> intro b <;> fin_cases b <;> rfl

theorem publish : Pass true Creation.finishCode := by
  apply switch _ _ (either (fun _ => rfl) scan)
  apply flow;intro b;fin_cases b <;> rfl

theorem creation : Pass true Creation.createCode := switch _ prepare publish

end DCH.Merger.Physical.PhaseCode
