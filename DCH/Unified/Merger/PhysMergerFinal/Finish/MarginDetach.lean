module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginFree
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Margin
open ArchivePath SpineCore.Extract
open TieBookWrapper (Row)
open FingerTree24Mut (Step)
variable {x : Data} {h f k g : Heap} {root : ℕ} {l xs r : List ℕ} {s t : ArchivePath.State}

variable {w e : Bool} {u v : List ℕ}

open TwoPhaseEngine

def ports (w e : Bool) := cells.take ((if w then 2 else 0) + (if e then 2 else 0))

def detach (w e : Bool) : Routine 124 10 :=
  .seq 0 (pull w e) ((freeBatch (ports w e)).toRoutine 0)

theorem detach_runs (sp : Split s.heap h f)
    (rd : Present x root h l (u ++ v) r)
    (a : Wing w u) (b : Wing e v) (active : w || e)
    (top : s.reg 31 = .ptr root) (before : s.reg 5 = optPtr (l ++ u).getLast?)
    (after : s.reg 6 = front (v ++ r)) :
    ∃ t g k, (detach w e).Runs s t 4128 s.size ∧ Split t.heap k f ∧
      Removed x root h g l (u ++ v) r ∧ Region g k (u ++ v) ∧ Saved t h root l (u ++ v) r := by
  obtain ⟨t,g,run,part,out,sv⟩ := pull_runs sp rd a b active top before after
  have table : (ports w e).map t.reg = (u ++ v).map Word.ptr := by
    have n : (if w then 2 else 0) + (if e then 2 else 0) = ((u ++ v).map Word.ptr).length := by
      rw [List.length_map,List.length_append,size_wing a,size_wing b]
    rw [ports,n,List.map_take,recorded sv.data,words,List.take_left]
  have live (i) (m : i ∈ u ++ v) : i ∈ g := by
    rw [←Finmap.mem_keys,out.keys,Finmap.mem_keys]
    exact rd.walk.1.member (List.mem_append_right _ (List.mem_append_left _ m))
  have nd := (List.nodup_append.mp (List.nodup_append.mp rd.unique).2.1).1
  obtain ⟨z,k,ev,reg,last,freed⟩ := freeBatch_exec part table live nd
  have go := (Step.sound _ 0 ev).1
  have price : (freeBatch (ports w e)).allocs = 0 ∧ (freeBatch (ports w e)).cost ≤ 15 := by
    cases w <;> cases e <;> decide
  rw [price.1,Nat.add_zero] at go
  exact ⟨_,_,_,(Routine.seq_runs _ run go).mono (by omega) (max_le le_rfl run.output_size),last,
    out,freed,sv.keep (fun j _ => congrFun reg j)⟩

end Margin

end DCH.Unified.Merger.PhysMergerFinal.Finish
