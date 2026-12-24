module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TestPorts
import Mathlib.Tactic

/-! A physical branch that restores the eight initially empty scratch registers. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Boundary
open PointerMachine DCH.Unified.JoinDelete
open TieBookWrapper (Heap bit)
open FingerTree24Mut (Step)
open RegisterMap (store program)
set_option maxRecDepth 8192
set_option maxHeartbeats 700000

variable {n : ℕ} (bank : Fin 8 ↪ Fin n) (site vertex : Fin n)
  {s t : Store n 10} {east value : Bool} {k limit : ℕ}

def localInput (a b : Word) (g : Heap) : Mem :=
  ⟨![a,b,.nil,.nil,.nil,.nil,.nil,.nil],g⟩

def copy : Step n 10 := .seq (.copy site (bank 0)) (.copy vertex (bank 1))
def inspect (east : Bool) : Code := .seq 2 (test east) ((Step.const 0 6).toRoutine 2)
def clear : Step 8 10 :=
  Step.seqList [.clear 0,.clear 1,.clear 2,.clear 3,.clear 4,.clear 5,.clear 6,.clear 7]

def resume (code : Routine n 10) := Routine.seq (bank 2) (program (clear.toRoutine 2) bank) code

def branch (east : Bool) (code : Bool → Routine n 10) :=
  Routine.seq (bank 2) ((copy bank site vertex).toRoutine (bank 2)) <|
    .seq (bank 2) (program (inspect east) bank)
      (ifEq (bank 7) (bank 6) (resume bank (code false)) (resume bank (code true)))

private theorem put_input (empty : ∀ i, s.reg (bank i) = .nil) :
    store bank s.reg (localInput (s.reg site) (s.reg vertex) s.heap) =
      (s.put (bank 0) (s.reg site)).put (bank 1) (s.reg vertex) := by
  apply (Store.mk.injEq ..).mpr
  refine ⟨?_,rfl⟩
  funext i
  by_cases mem : ∃ j, bank j = i
  · obtain ⟨j,rfl⟩ := mem
    simp only [RegisterMap.inside, Store.put]
    simp only [Function.update_apply, bank.injective.eq_iff,empty]
    fin_cases j <;> rfl
  have ne : ∀ j, bank j ≠ i := fun j eq => mem ⟨j,eq⟩
  simp [RegisterMap.outside bank s.reg _ ne,Store.put,
    Function.update_of_ne (ne 0).symm,Function.update_of_ne (ne 1).symm]

theorem copy_runs (empty : ∀ i, s.reg (bank i) = .nil) (apart : vertex ≠ bank 0) :
    ((copy bank site vertex).toRoutine (bank 2)).Runs s
      (store bank s.reg (localInput (s.reg site) (s.reg vertex) s.heap)) 3 s.size := by
  rw [put_input bank site vertex empty]
  apply (Step.sound _ _ _).1
  simp [copy,Step.exec,Store.put,Function.update_of_ne apart]

theorem resume_runs {code : Routine n 10} (empty : ∀ i, s.reg (bank i) = .nil)
    (u : Mem) (same : u.heap = s.heap) (run : code.Runs s t k limit) :
    (resume bank code).Runs (store bank s.reg u) t (15+1+k) limit := by
  have reset : clear.exec u = some (RegisterMap.gather bank s) := by
    have eq : s.reg ∘ bank = (fun _ => .nil) := funext empty
    simp [clear,Step.seqList,Step.exec,RegisterMap.gather,eq,Store.put,same]
    funext i;fin_cases i <;> rfl
  have clear_ := RegisterMap.runs _ bank s.reg (Step.sound _ 2 reset).1
  rw [RegisterMap.store_gather] at clear_
  exact (Routine.seq_runs _ clear_ run).mono le_rfl
    (max_le (show u.size ≤ limit by rw [Store.size,same];exact run.input_size) le_rfl)

theorem branch_runs {code : Bool → Routine n 10}
    (empty : ∀ i, s.reg (bank i) = .nil) (apart : vertex ≠ bank 0)
    (detected : ∃ u, (test east).Runs (localInput (s.reg site) (s.reg vertex) s.heap) u 12 s.size ∧
      u.heap = s.heap ∧ u.reg 7 = bit value)
    (run : (code value).Runs s t k limit) :
    (branch bank site vertex east code).Runs s t (36+k) limit := by
  obtain ⟨u,go,eq,mark⟩ := detected
  let v := u.put 6 (.scalar 0)
  have constant : ((Step.const (F:=10) 0 6).toRoutine 2).Runs u v 1 u.size :=
    (Step.sound _ _ rfl).1
  have read : (inspect east).Runs (localInput (s.reg site) (s.reg vertex) s.heap) v 14 s.size :=
    (Routine.seq_runs 2 go constant).mono le_rfl (max_le le_rfl (by rw [Store.size,eq];exact le_rfl))
  let y := store bank s.reg v
  have answer : y.reg (bank 7) = bit value := (RegisterMap.inside ..).trans
    (by simp [v,Store.put,mark])
  have match_ : y.reg (bank 6) = .scalar 0 := (RegisterMap.inside ..).trans
    (by simp [v,Store.put])
  have call := resume_runs bank empty v eq run
  have pick : (ifEq (bank 7) (bank 6) (resume bank (code false)) (resume bank (code true))).Runs
      y t (15+1+k+1) limit := by
    have cap : y.size ≤ limit := call.input_size
    cases value
    · exact (ifEq_true (answer.trans match_.symm) call).mono le_rfl (max_le cap le_rfl)
    have no : y.reg (bank 7) ≠ y.reg (bank 6) := by rw [answer,match_];norm_num [bit]
    exact (ifEq_false no call).mono le_rfl (max_le cap le_rfl)
  have first := copy_runs bank site vertex empty apart
  have second := RegisterMap.runs _ bank s.reg read
  exact (Routine.seq_runs (bank 2) first (Routine.seq_runs (bank 2) second pick)).mono
    (by omega) (max_le run.input_size (max_le run.input_size le_rfl))

end DCH.Unified.Merger.PhysMergerFinal.Finish.Boundary
