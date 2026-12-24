module

public import DCH.Hull.ChartSlotTrace
import Mathlib.Tactic

/-! Certify the absence of release instructions in assembled merger
creation code. The check descends through linked fragments, branches,
and loop control, without expanding the numerical label encoding. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine RecordFields FingerTree.Code FingerTree.Code.Flow Merger.Physical
open scoped Classical

def keepOp : Op → Bool
  | .release _ => false
  | _ => true

def Checked {n} (code : Link.Bytecode n) := ∀i,Allowed true (code i)

theorem checkedBlocks {B : Type} [Fintype B] (b : B → Block B)
    (ok : ∀i,(b i).ops.all keepOp=true) : Checked (instruction b) := by
  intro pc
  unfold instruction codeAt
  split
  · rename_i hit
    have safe := List.all_eq_true.mp (ok _) _ (List.getElem_mem hit)
    have good {L : Type} (u : Op) (next : L) (h : keepOp u=true) : Allowed true (u.instr next) := by
      cases u <;> trivial
    exact good _ _ safe
  · cases (b _).jump <;> trivial

variable {A B : ℕ} {a : Link.Bytecode A} {b : Link.Bytecode B}

theorem Checked.either (one_ : Checked a) (two_ : Checked b) : Checked (Branch.eitherCode a b) := by
  intro pc;refine Fin.addCases (fun i => ?_) (fun i => ?_) pc
  · have ok := one_ i
    simp only [Branch.eitherCode,Fin.addCases_left]
    cases h : a i <;> simp_all [Allowed,Link.rename]
  · have ok := two_ i
    simp only [Branch.eitherCode,Fin.addCases_right]
    cases h : b i <;> simp_all [Allowed,Link.rename]

theorem Checked.switch (one_ : Checked a) (two_ : Checked b) (f : Fin A → Fin B) :
    Checked (Branch.switchCode a b f) := by
  intro pc;refine Fin.addCases (fun i => ?_) (fun i => ?_) pc
  · have ok := one_ i
    simp only [Branch.switchCode,Fin.addCases_left]
    cases h : a i <;> simp_all [Allowed,Link.rename]
  · have ok := two_ i
    simp only [Branch.switchCode,Fin.addCases_right]
    cases h : b i <;> simp_all [Allowed,Link.rename]

theorem Checked.link (one_ : Checked a) (two_ : Checked b) (j : Fin B) :
    Checked (Link.thenCode a b j) := by
  intro pc;refine Fin.addCases (fun i => ?_) (fun i => ?_) pc
  · have ok := one_ i
    simp only [Link.thenCode,Fin.addCases_left]
    cases h : a i <;> simp_all [Allowed,Link.rename]
  · have ok := two_ i
    simp only [Link.thenCode,Fin.addCases_right]
    cases h : b i <;> simp_all [Allowed,Link.rename]

theorem Checked.loop {p : Fragment} (ok : Checked p.code) (r z : Fin 10) :
    Checked (p.repeatUntil r z).code := by
  intro pc;refine Fin.addCases (fun i => ?_) (fun i => ?_) pc
  · simp only [Fragment.repeatUntil,Fragment.repeatCode,Fin.addCases_left];split <;> trivial
  · have h := ok i
    simp only [Fragment.repeatUntil,Fragment.repeatCode,Fin.addCases_right]
    cases op : p.code i <;> simp_all [Allowed,Link.rename]

theorem Checked.seq {p q : Fragment} (first : Checked p.code) (last : Checked q.code) :
    Checked (p.seq q).code := first.link last _

theorem straight (ops : List Op) (ok : ops.all keepOp=true) :
    Checked (Fragment.straight ops).code := by
  apply checkedBlocks (Fragment.straightBlocks ops)
  intro i
  simp [Fragment.straightBlocks]
  split <;> first | exact List.all_eq_true.mp ok | simp

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
