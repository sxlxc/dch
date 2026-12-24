module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenHitLog
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutUndoCells
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Margin
open FingerTree24Mut (Step)
open Indexing.Old (Journal entry)
open CutUndo (Reg Regs Scratch ReadsAs Edits clearAt clearAll)

def reg (i : Fin 48) : Reg := Fin.natAdd 8 (Fin.castAdd 24 i)
theorem reg_ne (i : Fin 48) : reg i ≠ 3 := by simp [reg,Fin.ext_iff];omega

def point (o : Bool) := if o then Indexing.Old.originSlot else Indexing.Old.slot
def triple (o : Bool) (book : Journal) (a : Fin 8) :=
  (book (point o a 0),book (point o a 1),book (point o a 2))

def fields (tag : Word) : List (Fin 10) :=
  if tag = .scalar 1 then [3,4,5,6] else [6,7,8,9]

def one (o : Bool) (a : Fin 8) : Step 80 10 :=
  let t := reg (point o a 1)
  let z := reg (point o a 0)
  .ifEq t 0 .skip (if o then clearAll t z [4,5] else .ifEq (reg (point o a 2)) 1 (clearAll t z [3,4,5,6]) (clearAll t z [6,7,8,9]))

def steps (o : Bool) : List (Fin 8) → Routine 80 10
  | [] => .skip _ _
  | a :: ops => .seq 0 ((one o a).toRoutine 0) (steps o ops)

def affect (o : Bool) (book : Journal) (a : Fin 8) : CutUndo.Predicate :=
  fun i j w => (triple o book a).2.1 = .ptr i ∧ j ∈ (if o then [4,5] else fields (triple o book a).2.2) ∧ w = (triple o book a).1

abbrev change := affect false

def erase (o : Bool) (book : Journal) (ops : List (Fin 8)) : CutUndo.Predicate :=
  fun i j w => ∃ a ∈ ops, affect o book a i j w

def valid (o : Bool) (book : Journal) (h : Heap) (a : Fin 8) :=
  (triple o book a).2.1 = .nil ∨ ∃ i ∈ h, (triple o book a).2.1 = .ptr i

def holds (book : Journal) (r : Regs) :=
  r 0 = .nil ∧ r 1 = .scalar 1 ∧ ∀ i, r (reg i) = book i

variable {o : Bool} {m : Scratch} {book : Journal} {a : Fin 8} {ops : List (Fin 8)}

theorem one_exec (ready : holds book m.reg) (live : valid o book m.heap a) :
    ∃ n, (one o a).exec m = some n ∧ holds book n.reg ∧
      Edits m.heap n.heap (affect o book a) := by
  have mark : m.reg (reg (point o a 1)) = (triple o book a).2.1 := ready.2.2 _
  have tag : m.reg (reg (point o a 2)) = (triple o book a).2.2 := ready.2.2 _
  simp only [one,Step.exec,mark,ready.1]
  rcases live with nil | ⟨i,mem,ptr⟩
  · exact ⟨m,by simp [nil],ready,Edits.stay _ (by simp [affect,nil])⟩
  obtain ⟨u,run,same,act⟩ := CutUndo.clearAll_exec ready.1 mem (mark.trans ptr)
    (ready.2.2 (point o a 0)) (reg_ne _) (reg_ne _) ((if o then [4,5] else fields (triple o book a).2.2))
  refine ⟨_,?_,⟨(same _ (by decide)).trans ready.1,(same _ (by decide)).trans ready.2.1,
    fun _ => (same _ (reg_ne _)).trans (ready.2.2 _)⟩,act.congr ?_⟩
  · rw [fields] at run
    simp only [ptr,reduceCtorEq,ite_false]
    cases o
    · simp only [Bool.false_eq_true,ite_false,Step.exec,ready.2.1,tag] at run ⊢
      split_ifs at * <;> exact run
    · exact run
  intro i j w
  unfold affect
  rw [ptr]
  simp [eq_comm,triple]

theorem steps_runs (ready : holds book m.reg) (pre : ∀ a ∈ ops, valid o book m.heap a) :
    ∃ n, (steps o ops).Runs m n (32 * ops.length + 1) m.size ∧
      holds book n.reg ∧ Edits m.heap n.heap (erase o book ops) := by
  induction ops generalizing m with
  | nil => exact ⟨_,(Routine.skip_runs m).mono (by decide) le_rfl,ready,Edits.stay _ (by simp [erase])⟩
  | cons a ops ih =>
    obtain ⟨u,ev,kept,act⟩ := one_exec ready (pre _ List.mem_cons_self)
    have live : ∀ j ∈ ops, valid o book u.heap j := by
      intro j mj
      exact (pre _ (.tail _ mj)).imp_right fun ⟨i,m,ptr⟩ => ⟨i,act.keep m,ptr⟩
    obtain ⟨v,tail,hold,rest⟩ := ih kept live
    have time : (one o a).cost ≤ 31 := by cases o <;> simp [one,Step.cost,clearAll,clearAt]
    have none : (one o a).allocs = 0 := by cases o <;> rfl
    have run := (Step.sound _ 0 ev).1
    rw [none,Nat.add_zero] at run
    refine ⟨_,(Routine.seq_runs 0 run tail).mono (by simp only [List.length_cons];omega)
      (max_le le_rfl run.output_size),hold,(act.seq rest).congr ?_⟩
    intro i j w
    simp [erase]

end Margin

end DCH.Unified.Merger.PhysMergerFinal.Finish
