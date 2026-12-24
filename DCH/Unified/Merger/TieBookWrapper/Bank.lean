module
public import DCH.Unified.Merger.TieBookWrapper.Interface
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TieBookWrapper
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open scoped Classical

abbrev Width (M : DisjointPaddedMerger) := M.regs + 6
abbrev Machine (M : DisjointPaddedMerger) := Routine (Width M) 10
abbrev State (M : DisjointPaddedMerger) := Store (Width M) 10

def bank (M : DisjointPaddedMerger) : Fin 16 ↪ Fin (Width M) where
  toFun i := if h : i.val < 10 then ⟨i.val,by have := M.hregs;unfold Width;omega⟩
    else ⟨M.regs + (i.val-10),by unfold Width;omega⟩
  inj' := by
    intro i j eq
    have e := congrArg Fin.val eq
    have := M.hregs
    apply Fin.ext
    dsimp only at e
    split_ifs at e <;> simp only at e <;> omega

def view {M : DisjointPaddedMerger} (s : State M) : Mem := RegisterMap.gather (bank M) s
def embed (M : DisjointPaddedMerger) (P : Code) : Machine M := RegisterMap.program P (bank M)
def seq {M : DisjointPaddedMerger} (P Q : Machine M) := Routine.seq (bank M 8) P Q
def body {M : DisjointPaddedMerger} (s : State M) := s.base (R:=M.regs) (K:=6)

variable {M : DisjointPaddedMerger} {s t : State M} {k p : ℕ}

theorem embed_runs {P : Code} {y : Mem} (run : P.Runs (view s) y k p) :
    ∃ z, (embed M P).Runs s z k p ∧ view z = y := by
  have go := RegisterMap.runs P (bank M) s.reg run
  unfold view at go
  rw [RegisterMap.store_gather] at go
  exact ⟨_,go,RegisterMap.gather_store ..⟩

theorem call_runs {P : Routine M.regs 10} {y : Store M.regs 10}
    (run : P.Runs (body s) y k p) :
    ∃ z : State M, (P.bank 6).Runs s z k p ∧ (view z).heap = y.heap ∧
      (view z).reg 0 = y.reg ⟨0,by have := M.hregs;omega⟩ ∧
      (view z).reg 9 = y.reg ⟨9,by have := M.hregs;omega⟩ ∧
      (view z).reg 10 = (view s).reg 10 ∧ (view z).reg 11 = (view s).reg 11 ∧
      (view z).reg 12 = (view s).reg 12 := by
  let z := y.extend (s.extra (R:=M.regs) (K:=6))
  have go := P.bank_runs (s.extra (R:=M.regs) (K:=6)) run
  unfold body at go
  rw [Store.extend_base] at go
  have inside (i : Fin M.regs) : z.reg (Fin.castAdd 6 i) = y.reg i := by
    simp [z,Store.extend]
  have outside (i : Fin 6) : z.reg (Fin.natAdd M.regs i) = s.reg (Fin.natAdd M.regs i) := by
    simp [z,Store.extend,Store.extra]
  refine ⟨z,go,rfl,?_,?_,outside 0,outside 1,outside 2⟩
  · change z.reg (bank M 0) = _
    rw [← inside];congr 1
  · change z.reg (bank M 9) = _
    rw [← inside];congr 1

theorem sizeView (s : State M) : (view s).size = s.size := rfl

theorem chooseYes {P Q : Machine M} {i j : Fin 16} (eq : (view s).reg i = (view s).reg j)
    (run : P.Runs s t k p) : (ifEq (bank M i) (bank M j) P Q).Runs s t (k+1) p :=
  (ifEq_true (Q:=Q) (x:=bank M i) (y:=bank M j) eq run).mono le_rfl (max_le run.input_size le_rfl)

theorem chooseNo {P Q : Machine M} {i j : Fin 16} (ne : (view s).reg i ≠ (view s).reg j)
    (run : Q.Runs s t k p) : (ifEq (bank M i) (bank M j) P Q).Runs s t (k+1) p :=
  (ifEq_false (P:=P) (x:=bank M i) (y:=bank M j) ne run).mono le_rfl (max_le run.input_size le_rfl)

end DCH.Unified.Merger.TieBookWrapper
