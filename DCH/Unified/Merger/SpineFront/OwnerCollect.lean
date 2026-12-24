module
public import DCH.Unified.Merger.SpineFront.OwnerOnce
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Crossing
open ArchivePath

variable {x : Data} {root : ℕ} {base h f : Heap} {s : State} {js : List Port}

theorem collect_runs (graph : Graph x root base) (sp : Split s.heap h f)
    (zero : s.reg 34 = .nil) (safe : ∀ i ∈ js, 34 ≤ i.val)
    (args : ∀ j ∈ js, s.reg j = .nil ∨ ∃ z ∈ x.both, s.reg j = .ptr z.addr ∧ Ready z h) :
    ∃ t k, (collect js).Runs s t (1 + js.length * (oneCost + 3 + js.length)) s.size ∧
      Split t.heap k f ∧ Erased h k (targets x (js.map s.reg)) ∧ saved s t := by
  induction js with
  | nil =>
    exact ⟨s,h,(Routine.skip_runs s).mono (by simp) le_rfl,sp,
      ⟨by simp [targets],fun _ _ => rfl⟩,fun _ _ => rfl⟩
  | cons j js ih =>
    obtain ⟨w,g,first,out,log,keep⟩ := ih (fun i m => safe i (.tail _ m))
      (fun i m => args i (.tail _ m))
    have eq := keep j (safe j List.mem_cons_self)
    have same : js.map w.reg = js.map s.reg := List.map_congr_left
      fun i m => keep i (safe i (.tail _ m))
    have nil := (keep 34 (by decide)).trans zero
    have step : ∃ t k,
        (ifEq j 34 (.skip 124 10) (once j js)).Runs w t (oneCost + js.length + 1) w.size ∧
        Split t.heap k f ∧ Erased h k (targets x ((j::js).map s.reg)) ∧ saved w t := by
      by_cases old : w.reg j = w.reg 34 ∨ w.reg j ∈ js.map w.reg
      · have skip : ∀ i, Word.ptr i ∈ (j::js).map s.reg ↔ Word.ptr i ∈ js.map s.reg := by
          intro i
          rw [List.map_cons,←eq,←same,List.mem_cons]
          rcases old with e|m
          · simp [e,nil]
          exact ⟨fun y => y.elim (fun n => n.symm ▸ m) id,.inr⟩
        refine ⟨w,g,?_,out,by unfold targets;simp only [skip];exact log,fun _ _ => rfl⟩
        by_cases e : w.reg j = w.reg 34
        · exact (ifEq_true e (Routine.skip_runs w)).mono (by omega) (by simp)
        exact (ifEq_false e (once_skip (old.resolve_left e))).mono (by omega) (by simp)
      obtain ⟨diff,fresh⟩ := not_or.mp old
      obtain ⟨z,mz,ptr,ready⟩ := (args j List.mem_cons_self).resolve_left (by rwa [eq,nil] at diff)
      have localReady : Ready z g := by
        apply ready.move
        intro i m
        apply log.other
        rintro ⟨y,my,hit,n⟩
        by_cases e : z = y
        · subst y;apply fresh;rw [eq,ptr,same];exact hit
        exact (site_unique graph mz).2 _ my e m n
      obtain ⟨t,k,go,part,released,save,_⟩ :=
        freeSite_runs out localReady (site_unique graph mz).1 (eq.trans ptr)
      exact ⟨t,k,(ifEq_false diff (once_call fresh go)).mono (by omega) (by simp),part,
        by rw [List.map_cons,ptr];exact log.thenFree released mz graph,save⟩
    obtain ⟨t,k,run,part,final,save⟩ := step
    refine ⟨t,k,(Routine.seq_runs 0 first run).mono ?_ (max_le le_rfl first.output_size),
      part,final,fun i m => (save _ m).trans (keep _ m)⟩
    rw [List.length_cons]
    nlinarith

end Crossing

end DCH.Unified.Merger.SpineFront
