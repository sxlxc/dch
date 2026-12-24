module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FeedPaths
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
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open FingerTree24Mut (Step)
open TieBookWrapper (Mem Micro)
open ArchivePath (Walk)
namespace Ends
variable {s : Mem} {xs : List ℕ} {i j : Fin 16} {field : Fin 10}

def next (field : Fin 10) : Micro := .seq (.copy 0 1) (.read 0 field 0)
def loop (field : Fin 10) : Routine 16 10 := repeatWhileNeq 0 8 8 ((next field).toRoutine 8)
def stop (s : Mem) (xs : List ℕ) := (s.put 0 .nil).put 1 ((xs.getLast?.map Word.ptr).getD (s.reg 1))

theorem loop_runs (path : Walk s.heap field xs) (cur : s.reg 0 = front xs)
    (nil : s.reg 8 = .nil) : (loop field).Runs s (stop s xs) (5*xs.length+1) s.size := by
  induction xs generalizing s with
  | nil =>
    have same : stop s [] = s := by
      apply (Store.mk.injEq ..).mpr
      refine ⟨?_,rfl⟩
      funext i
      change s.reg 0 = .nil at cur
      by_cases a : i = 0
      · simp +decide [Store.put,a,cur]
      by_cases b : i = 1
      · simp [Store.put,b]
      simp [Store.put,a,b]
    rw [same]
    exact whileNeq_done (cur.trans nil.symm)
  | cons a xs ih =>
    obtain ⟨⟨r,rd,k⟩,tail⟩ := path
    change s.reg 0 = .ptr a at cur
    let t := (s.put 1 (.ptr a)).put 0 (front xs)
    have ev : (next field).exec s = some t := by
      simp +decide [next,Step.exec,Store.put,cur,rd,k,t]
    have go := (Step.sound _ 8 ev).1
    have run := ih (s:=t) tail (by simp [t,Store.put]) (by simp +decide [t,Store.put,nil])
    have same : stop s (a::xs) = stop t xs := by
      apply (Store.mk.injEq ..).mpr
      refine ⟨?_,rfl⟩
      funext i
      by_cases z : i = 1
      · cases xs <;> simp +decide [z,t,Store.put,List.getLast?_cons]
      by_cases y : i = 0
      · simp +decide [y,t,Store.put]
      simp [z,y,t,Store.put]
    rw [same]
    exact (whileNeq_step (by rw [cur,nil];simp) go run).mono
      (by simp [next,Step.cost];omega) (by simp [next,Step.allocs,t,Store.size,Store.put])


def seek (field : Fin 10) (i j : Fin 16) : Routine 16 10 :=
  .seq 8 ((Step.seq (.copy i 0) (.clear 1)).toRoutine 8)
    (.seq 8 (loop field) (rCopy 1 j))

def arrive (s : Mem) (xs : List ℕ) (j : Fin 16) :=
  ((s.put 0 .nil).put 1 (optPtr xs.getLast?)).put j (optPtr xs.getLast?)

theorem seek_runs (path : Walk s.heap field xs) (cur : s.reg i = front xs)
    (nil : s.reg 8 = .nil) (j : Fin 16) :
    (seek field i j).Runs s (arrive s xs j) (5*xs.length+7) s.size := by
  let enter := (s.put 0 (s.reg i)).put 1 .nil
  have ev : (Step.seq (.copy i 0) (.clear 1)).exec s = some enter := rfl
  have go := (Step.sound _ 8 ev).1
  have run := loop_runs (s:=enter) path (by simp +decide [enter,Store.put,cur])
    (by simp +decide [enter,Store.put,nil])
  have same : stop enter xs = (s.put 0 .nil).put 1 (optPtr xs.getLast?) := by
    unfold stop enter
    apply (Store.mk.injEq ..).mpr
    refine ⟨?_,rfl⟩
    funext q
    by_cases b : q = 1
    · cases xs.getLast? <;> simp [Store.put,b,optPtr]
    by_cases a : q = 0
    · simp +decide [Store.put,a]
    simp [Store.put,a,b]
  rw [same] at run
  have ret := rCopy_runs ((s.put 0 .nil).put 1 (optPtr xs.getLast?)) 1 j
  have e : ((s.put 0 .nil).put 1 (optPtr xs.getLast?)).reg 1 = optPtr xs.getLast? := by
    simp [Store.put]
  rw [e] at ret
  exact (Routine.seq_runs 8 go (Routine.seq_runs 8 run ret)).mono
    (by simp [Step.cost];omega) (by simp [Step.allocs,enter,Store.put,Store.size])

end Ends

end DCH.Unified.Merger.PhysMergerFinal.Finish
