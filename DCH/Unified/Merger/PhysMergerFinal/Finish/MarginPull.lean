module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginPair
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

def prepare (w e : Bool) : Step 124 10 := .seq (west w) (east e)

def pull (w e : Bool) : Routine 124 10 :=
  .seq 0 ((prepare w e).toRoutine 0) extractSlabRoutine

theorem size_wing (a : Wing w u) :
    u.length = if w then 2 else 0 := by
  cases w
  · obtain rfl : u = [] := a
    rfl
  obtain ⟨_,_,rfl⟩ : ∃ i j, u = [i,j] := a
  rfl

theorem pull_runs (sp : Split s.heap h f)
    (rd : Present x root h l (u ++ v) r)
    (a : Wing w u) (b : Wing e v) (active : w || e)
    (top : s.reg 31 = .ptr root) (before : s.reg 5 = optPtr (l ++ u).getLast?)
    (after : s.reg 6 = front (v ++ r)) :
    ∃ t k, (pull w e).Runs s t 4112 s.size ∧ Split t.heap k f ∧
      Removed x root h k l (u ++ v) r ∧ Saved t h root l (u ++ v) r := by
  let m := s.put 5 (front ((u ++ v) ++ r))
  let z := m.put 6 (front r)
  have next : m.reg 6 = front (v ++ r) := by simp [m,Store.put,after]
  have prep : (prepare w e).exec s = some z := by
    rw [prepare,Step.exec,west_exec sp rd.walk a before after,Option.bind_some]
    exact east_exec (s:=m) sp rd.walk b next
  have small : 1 ≤ (u ++ v).length ∧ (u ++ v).length ≤ 24 := by
    rw [List.length_append,size_wing a,size_wing b]
    cases w <;> cases e <;> first | decide | contradiction
  obtain ⟨t,k,run,split,out,save⟩ := rd.extractSlab_runs (s:=z) small.1 small.2 sp
    (by simp +decide [z,m,Store.put,top]) (by simp +decide [z,m,Store.put])
    (by simp [z,Store.put])
  have go := (Step.sound _ 0 prep).1
  have price : (prepare w e).allocs = 0 ∧ (prepare w e).cost ≤ 15 := by
    cases w <;> cases e <;> decide
  rw [price.1,Nat.add_zero] at go
  have eq : z.size = s.size := rfl
  exact ⟨_,_,(Routine.seq_runs _ go run).mono (by omega) (by omega),split,out,save⟩

end Margin

end DCH.Unified.Merger.PhysMergerFinal.Finish
