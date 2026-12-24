module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.EventLimit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open GuardWindowBridge Schedule DisjointCoreBack.LocalSearch
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (repeatWhileNeq whileNeq_step whileNeq_done)
namespace Emit
variable {s : Splitter.Mem} {e : Event} {xs ys : List Event}

def relink (e : Event) (ys : List Event) : Event :=
  {e with row := Function.update e.row 3 (headE ys)}

def push (e : Event) (ys : List Event) := cons (relink e ys) ys

def collect : List Event → List Event → List Event
  | [], ys => ys
  | x::xs, ys => collect xs (push x ys)

def place : Splitter.Micro := .seq (.write 0 3 3) (.copy 0 3)

/-- Port 0 follows the incoming list in decreasing order. Only a new
divider is linked into port 3. A duplicate row is immediately released. -/
def turn : Splitter.Micro := .seqList [
  .read 0 3 1, .read 0 2 2,
  .ifEq 3 10 place (.seq (.read 3 2 4) (.ifEq 2 4 (.free 0) place)), .copy 1 0]

def loop : Splitter.Code := repeatWhileNeq 0 10 27 (turn.toRoutine 27)

theorem turn_runs (cur : s.reg 0 = .ptr e.slot) (zero : s.reg 10 = .nil)
    (acc : s.reg 3 = headE ys) (row : s.heap.lookup e.slot = some e.row)
    (old : ∀ a ∈ ys, s.heap.lookup a.slot = some a.row) :
    ∃ t, (turn.toRoutine 27).Runs s t 14 s.size ∧ t.reg 0 = e.row 3 ∧
      t.reg 3 = headE (push e ys) ∧ t.reg 10 = .nil ∧
      ((push e ys = relink e ys :: ys ∧ t.heap = s.heap.insert e.slot (relink e ys).row) ∨
       (push e ys = ys ∧ t.heap = s.heap.erase e.slot)) := by
  let u := (s.put 1 (e.row 3)).put 2 (e.row 2)
  have sound {t} (ev : turn.exec s = some t) :
      (turn.toRoutine 27).Runs s t 14 s.size := (Step.sound _ _ ev).1.mono (by decide) le_rfl
  cases ys with
  | nil =>
    change s.reg 3 = .nil at acc
    let t : Splitter.Mem := ⟨((u.put 3 (.ptr e.slot)).put 0 (e.row 3)).reg,
      s.heap.insert e.slot (relink e []).row⟩
    have ev : turn.exec s = some t := by
      simp +decide [turn,place,Step.seqList,Step.exec,Store.put,cur,row,zero,acc,t,u,relink]
      rfl
    exact ⟨t,sound ev,rfl,rfl,zero,.inl ⟨rfl,rfl⟩⟩
  | cons y ys =>
    change s.reg 3 = .ptr y.slot at acc
    let v := u.put 4 (y.row 2)
    have lk := old y List.mem_cons_self
    by_cases same : e.row 2 = y.row 2
    · let t : Splitter.Mem := ⟨(v.put 0 (e.row 3)).reg,s.heap.erase e.slot⟩
      have ev : turn.exec s = some t := by
        simp +decide [turn,Step.seqList,Step.exec,Store.put,cur,row,zero,acc,t,v,u,lk,
          same,Finmap.mem_of_lookup_eq_some row]
      have eq : push e (y::ys) = y::ys := by simp +decide [push,cons,relink,same]
      exact ⟨t,sound ev,rfl,by rw [eq];exact acc,zero,.inr ⟨eq,rfl⟩⟩
    let t : Splitter.Mem := ⟨((v.put 3 (.ptr e.slot)).put 0 (e.row 3)).reg,
      s.heap.insert e.slot (relink e (y::ys)).row⟩
    have ev : turn.exec s = some t := by
      simp +decide [turn,place,Step.seqList,Step.exec,Store.put,cur,row,zero,acc,t,v,u,lk,same,relink]
      rfl
    have eq : push e (y::ys) = relink e (y::ys)::y::ys := by simp +decide [push,cons,relink,same]
    exact ⟨t,sound ev,rfl,by rw [eq];rfl,zero,.inl ⟨eq,rfl⟩⟩

end Emit

end DCH.Unified.Merger.DisjointCoreTwoPhase
