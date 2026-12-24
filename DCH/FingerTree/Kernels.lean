module

public import DCH.FingerTree.FieldWrites
import Mathlib.Tactic

/-! Actual bytecode readback for two local (2,4)-tree rewrites. The caller
supplies the live record pointers in registers. No address arithmetic is used. -/

@[expose] public section
noncomputable section
namespace DCH.FingerTree.Code
open PointerMachine

def reg4 (a b c d : ℕ) (i : Fin 10) : Word :=
  match i.val with | 0 => .ptr a | 1 => .ptr b | 2 => .ptr c | 3 => .ptr d | _ => .nil

/-- A two-node insertion between live, distinct exterior neighbors costs
exactly six writes. All six outgoing horizontal links are read back from the
resulting heap, including both links between the newly installed nodes. -/
theorem linkTwo_call (a b c d : ℕ) (mem : Storage) (unique : [a,b,c,d].Nodup)
    (live : ∀ x ∈ [a,b,c,d], (mem.lookup x).isSome) :
    ∃ done_, ∃ run : (machine linkTwo).Call (state linkTwo 0 (reg4 a b c d) mem)
      (state linkTwo ⟨linkTwo.length,by omega⟩ (reg4 a b c d) done_),
      run.time = 6 ∧ read done_ a 1 = some (.ptr b) ∧ read done_ b 0 = some (.ptr a) ∧
        read done_ b 1 = some (.ptr c) ∧ read done_ c 0 = some (.ptr b) ∧
        read done_ c 1 = some (.ptr d) ∧ read done_ d 0 = some (.ptr c) := by
  have valid : ready (reg4 a b c d) mem linkTwo := by
    intro op hop
    simp only [linkTwo,List.mem_cons,List.not_mem_nil,or_false] at hop
    rcases hop with rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact ⟨_,rfl,live _ (by simp)⟩
  obtain ⟨done_,run,ht,hf⟩ := total_execution linkTwo (reg4 a b c d) mem valid
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at unique
  obtain ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd,_⟩ := unique
  refine ⟨done_,run,ht,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [hf]
  all_goals simp [observed,linkTwo,reg4,ab,ac,ad,bc,bd,cd,Ne.symm ab,Ne.symm ac,
    Ne.symm ad,Ne.symm bc,Ne.symm bd,Ne.symm cd]

def familyRegs (parent : ℕ) (cs : Children ℕ) (i : Fin 10) : Word :=
  match i.val with
  | 0 => .ptr parent
  | k+1 => ((cs.list[k]?).map Word.ptr).getD .nil

def familyArity : Children ℕ → Fin 3 | .two .. => 0 | .three .. => 1 | .four .. => 2

theorem family_ready (parent : ℕ) (cs : Children ℕ) (mem : Storage)
    (live : ∀ x ∈ parent::cs.list, (mem.lookup x).isSome) :
    ready (familyRegs parent cs) mem (familyCode (familyArity cs)) := by
  intro op hop
  cases cs <;> simp [familyCode,familyArity,List.mem_cons] at hop
  all_goals rcases hop with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    exact ⟨_,rfl,live _ (by simp [Children.list])⟩

theorem family_readback (parent : ℕ) (cs : Children ℕ) (mem done_ : Storage)
    (hf : ∀ u f, read done_ u f = observed (familyRegs parent cs)
      (familyCode (familyArity cs)) u f (read mem u f)) :
    (∀ x ∈ cs.list, read done_ x 2 = some (.ptr parent)) ∧
    ∀ j : Fin 4, read done_ parent ⟨3+j.val,by omega⟩ =
      some (((cs.list[j.val]?).map Word.ptr).getD .nil) := by
  constructor
  · intro x hx
    rw [hf]
    cases cs <;> simp [Children.list] at hx
    all_goals rcases hx with rfl|rfl|rfl|rfl <;>
      simp [familyCode,familyArity,observed,familyRegs,Children.list]
  · intro j
    rw [hf]
    cases cs <;> fin_cases j <;> simp [observed,familyRegs,familyCode,familyArity,Children.list]

/-- Each child's parent is installed, and unused child slots are reset to nil.
Allocated parent and child records are the only input assumptions. -/
theorem family_call (parent : ℕ) (cs : Children ℕ) (mem : Storage)
    (live : ∀ x ∈ parent::cs.list, (mem.lookup x).isSome) :
    let code := familyCode (familyArity cs)
    let reg := familyRegs parent cs
    ∃ done_, ∃ run : (machine code).Call (state code 0 reg mem)
      (state code ⟨code.length,by omega⟩ reg done_), run.time = cs.list.length+4 ∧
      (∀ x ∈ cs.list, read done_ x 2 = some (.ptr parent)) ∧
      (∀ j : Fin 4, read done_ parent ⟨3+j.val,by omega⟩ =
        some (((cs.list[j.val]?).map Word.ptr).getD .nil)) := by
  let code := familyCode (familyArity cs)
  let reg := familyRegs parent cs
  obtain ⟨done_,run,ht,hf⟩ := total_execution code reg mem (family_ready parent cs mem live)
  exact ⟨done_,run,ht.trans (by cases cs <;> rfl),family_readback parent cs mem done_ hf⟩

end DCH.FingerTree.Code
