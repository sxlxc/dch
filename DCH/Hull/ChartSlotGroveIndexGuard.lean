module

public import DCH.Hull.ChartSlotGroveIndexCopy
import Mathlib.Tactic

/-! Check the source-edit bytecode for writes to the private anchor field. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index.Guard
open PointerMachine RecordFields FingerTree.Code FingerTree.Code.Flow Merger.Physical
open scoped Classical

def Stable {L : Type} : Instruction (Fin 10) (Fin 9) L → Prop
  | .write _ f _ _ => f≠7
  | .release _ _ => False
  | _ => True

def keepOp : Op → Bool
  | .put q => decide (q.field≠7)
  | .release _ => false
  | _ => true

def Checked {n} (code : Link.Bytecode n) := ∀i,Stable (code i)

theorem checkedBlocks {B : Type} [Fintype B] (b : B → Block B)
    (ok : ∀i,(b i).ops.all keepOp=true) : Checked (instruction b) := by
  intro pc
  unfold instruction codeAt
  split
  · rename_i hit
    have safe := List.all_eq_true.mp (ok _) _ (List.getElem_mem hit)
    have good {L : Type} (u : Op) (next : L) (h : keepOp u=true) : Stable (u.instr next) := by
      cases u <;> simp_all [keepOp,Stable,Op.instr]
    exact good _ _ safe
  · cases (b _).jump <;> trivial

variable {A B : ℕ} {a : Link.Bytecode A} {b : Link.Bytecode B}

theorem Checked.link (one_ : Checked a) (two_ : Checked b) (j : Fin B) :
    Checked (Link.thenCode a b j) := by
  intro pc;refine Fin.addCases (fun i => ?_) (fun i => ?_) pc
  · have ok := one_ i
    simp only [Link.thenCode,Fin.addCases_left]
    cases h : a i <;> simp_all [Stable,Link.rename]
  · have ok := two_ i
    simp only [Link.thenCode,Fin.addCases_right]
    cases h : b i <;> simp_all [Stable,Link.rename]

theorem Checked.loop {p : Fragment} (ok : Checked p.code) (r z : Fin 10) :
    Checked (p.repeatUntil r z).code := by
  intro pc;refine Fin.addCases (fun i => ?_) (fun i => ?_) pc
  · simp only [Fragment.repeatUntil,Fragment.repeatCode,Fin.addCases_left];split <;> trivial
  · have h := ok i
    simp only [Fragment.repeatUntil,Fragment.repeatCode,Fin.addCases_right]
    cases op : p.code i <;> simp_all [Stable,Link.rename]

theorem Checked.seq {p q : Fragment} (first : Checked p.code) (last : Checked q.code) :
    Checked (p.seq q).code := first.link last _

theorem straight (ops : List Op) (ok : ops.all keepOp=true) :
    Checked (Fragment.straight ops).code := by
  apply checkedBlocks (Fragment.straightBlocks ops)
  intro i
  simp [Fragment.straightBlocks]
  split <;> first | exact List.all_eq_true.mp ok | simp

open JoinDelete.Physical JoinDelete.Physical.ForkPath.Borrowed
open Merger.Physical.SharedHandle

set_option maxRecDepth 4096 in
set_option maxHeartbeats 750000 in
theorem edit_checked (d : Bool) : Checked (ArenaEdit.edit d).code := by
  have register : Checked (Register.fragment d).code :=
    checkedBlocks (Register.blocks d) (by cases d <;> decide)
  have loop : Checked (Register.body d).code := by
    unfold Register.body
    apply Checked.seq
    · exact straight _ (by decide)
    · apply Checked.seq register
      exact straight _ (by decide)
  have add : Checked (Discovery.disjointProgram d).code := by
    unfold Discovery.disjointProgram
    apply Checked.seq
    · exact straight _ (by cases d <;> decide)
    · apply Checked.seq
      · exact loop.loop _ _
      · exact straight _ (by decide)
  have edit : Checked (TwoSource.spliceF d).code := by
    have sub : Checked (SourceSplice.text_ d) :=
      ((checkedBlocks SourceSplice.setup (by decide)).link
        (checkedBlocks (SourceRows.blocks d) (by cases d <;> decide)) _).link
        (checkedBlocks SourceSplice.blocks (by decide)) _
    have via : Checked (routedCode d) := (checkedBlocks (route d) (by cases d <;> decide)).link sub (SourceSplice.start d)
    exact via.link (checkedBlocks SharedHandle.restore (by decide)) (Flow.entry SharedHandle.restore 0)
  have finish : Checked (ArenaEdit.saveGuards d).code := straight _ (by cases d <;> decide)
  change Checked (ArenaEdit.editFragment d).code
  unfold ArenaEdit.editFragment
  apply Checked.seq _ finish
  exact Checked.seq add edit

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index.Guard
