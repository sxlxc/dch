module
public import DCH.Unified.Merger.SpineCore.Tick
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open HeapFrame
open TieBookWrapper (Mem Micro)
open FingerTree24Mut (Step)
namespace Clear

variable {s t v : Mem} {g h f : Heap} {todo : List Patch} {p : Phase} {es : List Entry}

theorem Kept.trans (a : Kept s t) (b : Kept t v) : Kept s v :=
  fun i m => (b i m).trans (a i m)

theorem loop_runs (a : Mask g h (es.map p.patch ++ todo)) (path : Path g p es)
    (sp : Split s.heap h f) (cur : s.reg 0 = head es) (nil : s.reg 8 = .nil) :
    ∃ t k, (loop p).Runs s t (16*es.length+1) s.size ∧ Split t.heap k f ∧
      Mask g k todo ∧ Kept s t := by
  induction es generalizing s h with
  | nil => exact ⟨s,h,whileNeq_done (cur.trans nil.symm),sp,a,fun _ _ => rfl⟩
  | cons e es ih =>
    change s.reg 0 = .ptr e.1 at cur
    obtain ⟨y,k,one,out,rest,nxt,kept⟩ := tick_runs a path.1 sp cur nil
    obtain ⟨t,l,more,part,done,save⟩ := ih rest path.2 out nxt ((kept 8 (by decide)).trans nil)
    have sz := one.output_size
    exact ⟨_,_,(whileNeq_step (by simp [cur,nil]) one more).mono
      (by simp only [List.length_cons];omega) (by omega),part,done,kept.trans save⟩

def pass (i : Fin 16) (p : Phase) :=
  Routine.seq 8 ((Step.copy i 0 : Micro).toRoutine 8) (loop p)

theorem pass_runs (i : Fin 16) (a : Mask g h (es.map p.patch ++ todo)) (path : Path g p es)
    (sp : Split s.heap h f) (cur : s.reg i = head es) (nil : s.reg 8 = .nil) :
    ∃ t k, (pass i p).Runs s t (16*es.length+3) s.size ∧ Split t.heap k f ∧
      Mask g k todo ∧ Kept s t := by
  let y := s.put 0 (s.reg i)
  have ev : (Step.copy i 0 : Micro).exec s = some y := rfl
  obtain ⟨t,k,go,out,rest,save⟩ := loop_runs (s:=y) a path sp cur nil
  refine ⟨_,_,(Routine.seq_runs 8 (Step.sound _ _ ev).1 go).mono ?_
    (max_le le_rfl le_rfl),out,rest,?_⟩
  · change 1 + 1 + (16 * es.length + 1) ≤ _
    omega
  intro j hj
  exact (save j hj).trans (Function.update_of_ne (show j ≠ 0 by omega) ..)

end Clear

end DCH.Unified.Merger.SpineCore
