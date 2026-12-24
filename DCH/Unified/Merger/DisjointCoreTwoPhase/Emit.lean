module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Banks
public import DCH.Unified.Merger.DisjointCoreBack.LocalLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Step)
open GuardWindowBridge Schedule
namespace Emit

/-- The ports mirror the ten fields consumed by the back search. The
divider pointer is the identity used for merging consecutive repeats. -/
def write : Splitter.Micro := .seqList [
  .alloc 11,.write 11 0 0,.write 11 1 1,.write 11 2 2,.write 11 3 3,.write 11 4 4,
  .write 11 5 5,.write 11 6 6,.write 11 7 7,.write 11 8 8,.write 11 9 9,.copy 11 3]

def code : Splitter.Micro := .seqList [
  .clear 10,.ifEq 3 10 write (.seq (.read 3 2 12) (.ifEq 2 12 .skip write))]

def row (s : Splitter.Mem) : TieBookWrapper.Row := fun j => s.reg (Fin.castLE (by decide) j)
def fresh (s : Splitter.Mem) (q : MergerBands.Update.Query) : Event :=
  ⟨s.heap.keys.sup Nat.succ,row s,q⟩

def cons (e : Event) : List Event → List Event
  | [] => [e]
  | x::xs => if e.row 2 = x.row 2 then x::xs else e::x::xs

def extend (h : Heap) (e : Event) : List Event → Heap
  | [] => h.insert e.slot e.row
  | x::_ => if e.row 2 = x.row 2 then h else h.insert e.slot e.row

variable {s : Splitter.Mem} {xs : List Event}

theorem write_exec (s : Splitter.Mem) :
    write.exec s = some ⟨((s.put 11 (.ptr (s.heap.keys.sup Nat.succ))).put 3
      (.ptr (s.heap.keys.sup Nat.succ))).reg,s.heap.insert (s.heap.keys.sup Nat.succ) (row s)⟩ := by
  simp +decide [write,Step.seqList,Step.exec,Store.put]
  congr 1
  funext j;fin_cases j <;> rfl

theorem code_runs (q : MergerBands.Update.Query)
    (head : s.reg 3 = headE xs) (live : ∀ e ∈ xs, s.heap.lookup e.slot = some e.row) :
    let e := fresh s q
    ∃ t, (code.toRoutine 27).Runs s t 29 (s.size+1) ∧
      t.reg 3 = headE (cons e xs) ∧ t.heap = extend s.heap e xs := by
  intro e
  have sound {t} (ev : code.exec s = some t) :
      (code.toRoutine 27).Runs s t 29 (s.size+1) :=
    (Step.sound _ _ ev).1.mono (by decide) le_rfl
  have same (a : Word) : row ((s.put 10 .nil).put 12 a) = row s := by
    funext i;fin_cases i <;> rfl
  cases xs with
  | nil =>
    let u := s.put 10 .nil
    have ev : code.exec s = write.exec u := by
      change s.reg 3 = .nil at head
      simp +decide [code,Step.seqList,Step.exec,Store.put,u,head]
    rw [write_exec] at ev
    refine ⟨_,sound ev,rfl,?_⟩
    have eq : row u = row s := by funext i;fin_cases i <;> rfl
    rw [eq];rfl
  | cons x xs =>
    have lk := live x List.mem_cons_self
    change s.reg 3 = .ptr x.slot at head
    let u := (s.put 10 .nil).put 12 (x.row 2)
    by_cases test : s.reg 2 = x.row 2
    · have ev : code.exec s = some u := by
        simp +decide [code,Step.seqList,Step.exec,Store.put,u,head,lk,test]
      have eq : e.row 2 = x.row 2 := test
      exact ⟨u,sound ev,by rw [cons,ite_eq_left eq];exact head,
        by rw [extend,ite_eq_left eq];rfl⟩
    have ev : code.exec s = write.exec u := by
      simp +decide [code,Step.seqList,Step.exec,Store.put,u,head,lk,test]
    rw [write_exec] at ev
    have ne : e.row 2 ≠ x.row 2 := test
    refine ⟨_,sound ev,by rw [cons,ite_eq_right ne];rfl,?_⟩
    rw [extend,ite_eq_right ne,show row u = row s from same _];rfl

end Emit

end DCH.Unified.Merger.DisjointCoreTwoPhase
