module

public import DCH.Unified.Merger.SmallSideMerger.Wire
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SmallSideMerger
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine
open FingerTree24Mut (Step)

namespace Scrub
open Release

/-- A non-head hull vertex has a nonempty predecessor after wiring. -/
def wash (top : Word) (i : ℕ) (r : Row) : Row :=
  Function.update (if r 4 = .nil ∧ .ptr i ≠ top then Function.update r 5 .nil else r) 6 .nil

def brush (p : Fin 16) : Step 16 10 := .seqList [
  .read p 4 13,.ifEq 13 8 (.ifEq p 2 .skip (.write p 5 8)) .skip,.write p 6 8]

def visit : Step 16 10 := .seqList [.read 10 2 12,brush 10,brush 12,.read 10 1 10]

def loop : CertRefine.Program := repeatWhileNeq 10 8 8 (visit.toRoutine 8)

variable {s : Mem} {i k : ℕ} {r v : Row} {top : Word} {h frame : Rows 10}

theorem brush_exec {p : Fin 16} (ne : p ≠ 13) (ptr : s.reg p = .ptr i)
    (lk : s.heap.lookup i = some r) (head' : s.reg 2 = top) (nil : s.reg 8 = .nil) :
    (brush p).exec s = some ⟨(s.put 13 (r 4)).reg,s.heap.insert i (wash top i r)⟩ := by
  by_cases y : Word.ptr i = top
  · rw [← y] at head' ⊢
    by_cases x : r 4 = .nil <;> simp +decide [brush,Step.seqList,Step.exec,ptr,lk,Store.put,ne,head',nil,wash,x]
  by_cases x : r 4 = .nil <;> simp +decide [brush,Step.seqList,Step.exec,ptr,lk,Store.put,ne,head',nil,wash,x,y]

theorem visit_runs (heap : s.heap = h ∪ frame) (ptr : s.reg 10 = .ptr i)
    (lk : h.lookup i = some r) (cache : r 2 = .ptr k) (rd : h.lookup k = some v)
    (ne : i ≠ k) (head' : s.reg 2 = top) (nil : s.reg 8 = .nil) :
    ∃ t, (visit.toRoutine 8).Runs s t 25 s.size ∧
      t.heap = (h.insert i (wash top i r)).insert k (wash top k v) ∪ frame ∧
      t.reg 10 = r 1 ∧ ∀ j : Fin 16, j ≠ 10 → j ≠ 12 → j ≠ 13 → t.reg j = s.reg j := by
  have li : s.heap.lookup i = some r := by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk),lk]
  have lv : s.heap.lookup k = some v := by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]
  let a := s.put 12 (.ptr k)
  let b : Mem := ⟨(a.put 13 (r 4)).reg,s.heap.insert i (wash top i r)⟩
  let c : Mem := ⟨(b.put 13 (v 4)).reg,b.heap.insert k (wash top k v)⟩
  have one : (Step.read 10 2 12).exec s = some a := by simp [Step.exec,ptr,li,cache,a]
  have two : (brush 10).exec a = some b :=
    brush_exec (by decide) (by simp +decide [a,Store.put,ptr]) li
      (by simp +decide [a,Store.put,head']) (by simp +decide [a,Store.put,nil])
  have three : (brush 12).exec b = some c :=
    brush_exec (by decide) (by simp +decide [b,a,Store.put])
      ((Finmap.lookup_insert_of_ne _ ne.symm).trans lv)
      (by simp +decide [b,a,Store.put,head']) (by simp +decide [b,a,Store.put,nil])
  have four : (Step.read 10 1 10).exec c = some (c.put 10 (r 1)) := by
    have lc : c.heap.lookup i = some (wash top i r) :=
      (Finmap.lookup_insert_of_ne _ ne).trans (Finmap.lookup_insert _)
    have cur : c.reg 10 = .ptr i := by simp +decide [c,b,a,Store.put,ptr]
    have e : wash top i r 1 = r 1 := by unfold wash;split <;> rfl
    simp [Step.exec,cur,lc,e]
  have ev : visit.exec s = some (c.put 10 (r 1)) :=
    Step.exec_seq one (Step.exec_seq two (Step.exec_seq three four))
  refine ⟨_,(Step.sound _ _ ev).1.mono (by decide) le_rfl,?_,by simp [Store.put],?_⟩
  · change (s.heap.insert i _).insert k _ = _
    rw [heap,Finmap.insert_union,Finmap.insert_union]
  intro j x y z
  simp [Store.put,c,b,a,x,y,z]

end Scrub
end DCH.Unified.Merger.SmallSideMerger
