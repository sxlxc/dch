module

public import DCH.Hull.ChartBucketSplitReverse
import Mathlib.Tactic

/-! The top-down reversal constructs exactly the queue expected by
the historical repair pass. The counter in the bound counts both
the reads and writes of each split. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Split.Log
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys hiding Event
open BucketMemory.Native.Historical (Preserves)
open Registry.Native (fresh fresh_free)
open Arena (front)
open scoped Classical

variable {c : Config} {h k d base view q : Rows 6} {m : Fleet} {fb : Row}
variable {w parent out : Word} {xs ys : List Event} {ids : List ℕ} {s : Small} {epoch : Epoch}

theorem loop_runs (source : Raw c.page c.tag d fb w parent xs) (heads : Heads c d xs)
    (initial : Built c fb base d s.heap view ids ys)
    (ready : Ready s w parent (front ids .nil)) :
    ∃t q js,loop.Runs s t (33*xs.length+1) (s.size+xs.length) ∧
      Built c fb base d t.heap q js (xs.reverse++ys) ∧ js.length=ids.length+xs.length ∧
      t.reg 2=front js .nil := by
  induction xs generalizing s w parent view ids ys with
  | nil =>
    change w=.nil at source
    subst w
    have done : more.target s=some false := by
      simp [more,Comparison.target,ready.2.2.2.1,ready.2.2.2.2,ResidentCommands.marker]
    exact ⟨s,view,ids,Routine.while_done done,initial,rfl,ready.2.2.1⟩
  | cons ev xs ih =>
    obtain ⟨i,v,a,rfl,rd,left,right,root,edge,cut,tail⟩ := source
    obtain ⟨u,run,eq,next_⟩ := copy_runs ready (initial.temp.reads _ _
      (initial.temp.archive.base _ _ rd))
    let j := fresh s.heap
    let z := row v parent (front ids .nil)
    have pushed : Built c fb base d u.heap (view.insert j z) (j::ids) (ev::ys) := by
      rw [eq]
      exact initial.push (ev:=ev) (fun e he => heads e (List.mem_cons.mpr
        (Or.inl (List.mem_singleton.mp he)))) left right root edge cut (fresh_free s.heap)
    obtain ⟨t,q,js,walk,done,len,last⟩ := ih tail (fun e he => heads e (.tail _ he)) pushed next_
    have more_ : more.target s=some true := by
      simp [more,Comparison.target,ready.2.2.2.1,ready.2.2.2.2,ResidentCommands.marker]
    have all_ := Routine.while_step more_ run walk
    have sz := run.output_size
    rw [List.length_cons] at len
    rw [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ⟨t,q,js,all_.mono (by omega) (by omega),done,by omega,last⟩

theorem reverse_runs (s : Small) (kept : Retained c s.heap m d)
    (source : Raw c.page c.tag d fb (s.reg 0) (s.reg 1) xs) (heads : Heads c d xs)
    (old : At c s.heap m epoch) :
    ∃t q js,reverseLog.Runs s t (33*xs.length+9) (s.size+xs.length) ∧
      Payload.Temp s.heap d t.heap q js ∧ Events c t.heap m fb (t.reg 2) xs.reverse ∧
      js.length=xs.length ∧ t.reg 2=front js .nil := by
  obtain ⟨u,init_,eq,ready⟩ := init_runs s
  have start : Built c fb s.heap d u.heap d [] [] := by
    rw [eq]
    exact ⟨Payload.Temp.nil kept.keep,rfl⟩
  obtain ⟨t,q,js,walk,built,len,last⟩ := loop_runs source heads start ready
  have both := Routine.seq_runs 13 init_ walk
  have size : u.size=s.size := congrArg (fun h : Rows 6 => h.keys.card) eq
  refine ⟨t,q,js,both.mono (by omega) (by omega),built.temp,⟨q,⟨built.temp.reads,?_⟩,?_⟩,
    by simpa using len,last⟩
  · intro i hit
    rw [built.temp.archive.keys] at hit
    rcases Finset.mem_union.mp hit with live|tmp
    · exact kept.outside i live
    · exact Or.inr (Finset.disjoint_left.mp (built.temp.free old) tmp)
  · rw [last]
    simpa only [List.append_nil] using built.queue

end DCH.Primal.Physical.ChartIndex.Buckets.Split.Log
