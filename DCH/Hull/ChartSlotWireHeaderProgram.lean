module

public import DCH.Merger.Machine.CreateDirectory
import Mathlib.Tactic

/-! The source-header code never writes field zero. This covers the concrete setup routine, including both cursor loops. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Creation.Reset
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice Alignment
open scoped Classical

def Stable {L : Type} : Instruction (Fin 10) (Fin 9) L → Prop
  | .write _ f _ _ => f≠0
  | .release _ _ => False
  | _ => True

def keepOp : Op → Bool
  | .put q => decide (q.field≠0)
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

theorem Checked.seq {p q : Fragment} (first : Checked p.code) (last : Checked q.code) :
    Checked (p.seq q).code := first.link last _

theorem straight (ops : List Op) (ok : ops.all keepOp=true) :
    Checked (Fragment.straight ops).code := by
  apply checkedBlocks (Fragment.straightBlocks ops)
  intro i
  simp [Fragment.straightBlocks]
  split <;> first | exact List.all_eq_true.mp ok | simp

theorem checked_header (d : Bool) : Checked (header d).code := by
  have q : Checked (SourceHeader.text_ d) :=
    ((checkedBlocks SourceHeader.setupCode (by decide)).link
      (checkedBlocks (SourceRows.blocks d) (by cases d <;> decide)) _).link
      (checkedBlocks SourceHeader.finish_ (by decide)) _
  exact q

theorem setup_checked : Checked setup.code :=
  ((((straight _ (by decide)).seq (checked_header false)).seq
    (straight _ (by decide))).seq (checked_header true)).seq (straight _ (by decide))

end DCH.Merger.Physical.SharedHandle.Creation.Reset
