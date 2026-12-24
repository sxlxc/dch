module
public import DCH.Unified.Merger.SpineCore.CutSurvey
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Ends
def putIf (i : Fin 16) (j : Fin 10) (v : Fin 16) : Micro :=
  .ifEq i 8 .skip (.write i j v)
def commit : Micro := .ifEq 3 4 .skip (.seq (putIf 4 8 5) (putIf 3 9 6))
def look : Micro := .seqList [.read 1 7 3,.read 2 7 4,.read 1 2 5,.read 2 2 6]
def visit : Micro := .seq (.read 1 1 2)
  (.seq (.ifEq 2 8 .skip (.seq look commit)) (.copy 2 1))
def run : Code := repeatWhileNeq 1 8 8 (visit.toRoutine 8)

variable {s : Mem} {a b : Loc} {p : Option ℕ} {v : Word} {r q : Row}

theorem putIf_exec {i k : Fin 16} (j : Fin 10) (nil : s.reg 8 = .nil)
    (ptr : s.reg i = optPtr p) (val : s.reg k = v) (mem : Valid s.heap p) :
    (putIf i j k).exec s = some {s with heap := updField s.heap p j v} := by
  cases p with
  | none => simp [putIf,Step.exec,nil,ptr,optPtr]
  | some n =>
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (mem n rfl))
    simp [putIf,Step.exec,nil,ptr,optPtr,lk,val,updField]

theorem commit_exec (nil : s.reg 8 = .nil)
    (l : s.reg 3 = optPtr a.shortcut) (u : s.reg 4 = optPtr b.shortcut)
    (c : s.reg 5 = .ptr a.cache) (d : s.reg 6 = .ptr b.cache)
    (ma : Valid s.heap a.shortcut) (mb : Valid s.heap b.shortcut) :
    commit.exec s = some {s with heap := update s.heap a b} := by
  have eq : s.reg 3 = s.reg 4 ↔ a.shortcut = b.shortcut := by
    rw [l,u]
    cases a.shortcut <;> cases b.shortcut <;> simp [optPtr]
  rw [commit,Step.exec,update]
  by_cases e : a.shortcut = b.shortcut
  · rw [ite_eq_left e,ite_eq_left (eq.mpr e)];rfl
  rw [ite_eq_right e,ite_eq_right (mt eq.mp e),Step.exec,putIf_exec _ nil u c mb,Option.bind_some]
  exact putIf_exec (s:={s with heap := updField s.heap b.shortcut 8 (.ptr a.cache)})
    9 nil l d (by simpa [Valid] using ma)

theorem visit_exec (cur : s.reg 1 = .ptr a.addr) (nil : s.reg 8 = .nil)
    (lk : s.heap.lookup a.addr = some r) (nxt : r 1 = .ptr b.addr)
    (l : r 7 = optPtr a.shortcut) (c : r 2 = .ptr a.cache)
    (rd : s.heap.lookup b.addr = some q) (u : q 7 = optPtr b.shortcut) (d : q 2 = .ptr b.cache)
    (ma : Valid s.heap a.shortcut) (mb : Valid s.heap b.shortcut) :
    ∃ t, visit.exec s = some t ∧ t.heap = update s.heap a b ∧
      t.reg 1 = .ptr b.addr ∧ t.reg 8 = .nil ∧ t.reg 0 = s.reg 0 ∧ t.reg 9 = s.reg 9 := by
  let y := s.put 2 (.ptr b.addr)
  let z := (((y.put 3 (r 7)).put 4 (q 7)).put 5 (r 2)).put 6 (q 2)
  have ev : look.exec y = some z := by
    simp +decide [look,Step.seqList,Step.exec,Store.put,y,z,cur,lk,rd]
  have go := commit_exec (s:=z) (a:=a) (b:=b) nil l u c d ma mb
  refine ⟨{z with heap := update s.heap a b}.put 1 (.ptr b.addr),?_,rfl,rfl,nil,rfl,rfl⟩
  have enter_ : (Step.read 1 1 2).exec s = some y := by simp [Step.exec,cur,lk,nxt,y]
  rw [visit,Step.exec,enter_,Option.bind_some]
  rw [Step.exec,Step.exec,ite_eq_right (by change Word.ptr b.addr ≠ s.reg 8; simp [nil]),
    Step.exec,ev,Option.bind_some,go,Option.bind_some]
  rfl

end Ends

end DCH.Unified.Merger.SpineCore.Init
