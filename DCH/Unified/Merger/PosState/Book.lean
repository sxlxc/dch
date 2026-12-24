module

public import DCH.Unified.Merger.PosState.Shelf
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Shelves
open SiteWorklistFast (FastSite)
open Trees

def book (b : Bool) : Step regs 10 := .seqList [
  .alloc 21,if b then .const 1 24 else .clear 24,.write 21 5 24,
  .write 21 7 13,.write 21 8 14,.write 21 9 15]

def pair : Step regs 10 := .seqList [
  .alloc 20,.alloc 22,.write 22 0 14,.write 22 2 20,.write 22 3 20,
  .alloc 23,.write 23 0 15,.write 23 2 20,.write 23 3 20]

def fill (b : Bool) : Step regs 10 := .seqList [
  .const (if b then 1 else 0) 24,.write 20 0 22,.write 20 1 23,
  .write 20 2 24,.write 20 3 13,.write 20 4 21,.write 21 1 22,.write 21 2 23]

def blank : Row := fun _ => .nil
def openRows (h : Rows 10) (x : FastSite) (z : Shelf) :=
  (((h.insert z.book x.cell.row).insert z.site blank).insert z.left
    (mark x.cell.first z.site)).insert z.right (mark x.cell.last z.site)

theorem book_runs {s : State} {b : Bool} {w : Word} {is : List FingerTree24Mut.Item} {p : ℕ}
    (a : Fingers s (openSite b w is p)) :
    ∃ t i, ((book b).toRoutine 8).Runs s t 11 (s.size+1) ∧
      t.heap = s.heap.insert i (openSite b w is p).cell.row ∧ i ∉ s.heap ∧
      t.reg 21 = .ptr i ∧ Fingers t (openSite b w is p) ∧ Trees.Saved s t := by
  let i := s.heap.keys.sup Nat.succ
  let t : State := ⟨((s.put 21 (.ptr i)).put 24 (Splitter.bitWord b)).reg,
    s.heap.insert i (openSite b w is p).cell.row⟩
  have ev : (book b).exec s = some t := by
    obtain ⟨root,x,y⟩ := a
    cases b <;> simp +decide [book,Step.exec,Step.seqList,Store.put,root,x,y,t,i,Splitter.bitWord]
    all_goals congr 1;funext j;fin_cases j <;> rfl
  refine ⟨t,i,by cases b <;> exact (Step.sound _ _ ev).1,rfl,fresh_notMem_heap _,by simp +decide [t,Store.put],?_,?_⟩
  · constructor <;> simp +decide [t,Store.put,a.root,a.first,a.last]
  simp +decide [Trees.Saved,t,Store.put]

private def addMark (g : Rows 10) (x : FastSite) (a l : ℕ) :=
  (g.insert a blank).insert l (mark x.cell.first a)

theorem pair_runs {s : State} {x : FastSite} {i : ℕ} {h : Rows 10}
    (a : Fingers s x) (heap : s.heap = h.insert i x.cell.row)
    (fresh : i ∉ h) (ptr : s.reg 21 = .ptr i) :
    ∃ t z, (pair.toRoutine 8).Runs s t 17 (s.size+3) ∧ t.heap = openRows h x z ∧
      Fresh h z ∧ t.reg 20 = .ptr z.site ∧ t.reg 21 = .ptr z.book ∧
      t.reg 22 = .ptr z.left ∧ t.reg 23 = .ptr z.right ∧ Fingers t x ∧ Trees.Saved s t := by
  let j := s.heap.keys.sup Nat.succ
  let l := (s.heap.insert j blank).keys.sup Nat.succ
  let r := (addMark s.heap x j l).keys.sup Nat.succ
  let z := Shelf.mk i j l r
  let t : State := ⟨(((s.put 20 (.ptr j)).put 22 (.ptr l)).put 23 (.ptr r)).reg,openRows h x z⟩
  have ev : pair.exec s = some t := by
    simp +decide [pair,Step.seqList,Step.exec,Store.put,a.first,a.last,t,openRows,z,r,addMark,
      l,j,mark,heap]
    exact ⟨rfl,rfl⟩
  have fj : j ∉ s.heap := fresh_notMem_heap _
  have fl : l ∉ s.heap.insert j blank := fresh_notMem_heap _
  have fr : r ∉ addMark s.heap x j l := fresh_notMem_heap _
  simp only [addMark,heap,Finmap.mem_insert,not_or] at fj fl fr
  have safe : Fresh h z := ⟨fresh,fl.2,⟨fr.1,fr.2.2⟩,Ne.symm fr.2.1,Ne.symm fl.1,fj⟩
  refine ⟨t,z,(Step.sound _ _ ev).1,rfl,safe,?_,?_,?_,?_,?_,?_⟩
  all_goals first | exact (by constructor <;> simp +decide [t,Store.put,a.root,a.first,a.last])
                  | simp +decide [t,z,Store.put,ptr]

end Shelves

end DCH.Unified.Merger.PosState
