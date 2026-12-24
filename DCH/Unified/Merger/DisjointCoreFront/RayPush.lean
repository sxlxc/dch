module
public import DCH.Unified.Merger.DisjointCoreFront.RayRows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open TieBookWrapper (Mem Micro Code Split)
open FingerTree24Mut (Step)
namespace Ray

theorem push_runs {g f : Heap} {s : Mem} {cs : List ℕ} {first last : Word}
    {q c : ℕ} {r : Row} (part : Split s.heap g f) (old : RowsAt g first last .nil cs)
    (head : s.reg 3 = first) (tail : s.reg 2 = last) (zero : s.reg 8 = .nil)
    (cur : s.reg 0 = .ptr q) (lk : f.lookup q = some r) (pay : r 2 = .ptr c) :
    ∃ t, (push.toRoutine 8).Runs s t 14 (s.size+1) ∧ Building f (c::cs) t ∧
      t.reg 0 = r 1 ∧ t.reg 1 = s.reg 1 := by
  have rd : s.heap.lookup q = some r := by rw [part.eq];exact rightRead part.sep lk
  let i := s.heap.keys.sup Nat.succ
  let u := ((s.put 5 (.ptr c)).put 0 (r 1)).put 4 (.ptr i)
  obtain ⟨ng,nf⟩ := part.fresh (i:=i) (fresh_notMem_heap _)
  cases old with
  | nil =>
    let t : Mem := ⟨((u.put 3 (.ptr i)).put 2 (.ptr i)).reg,s.heap.insert i (rayVertex .nil .nil c)⟩
    have ev : push.exec s = some t := by
      simp +decide [push,Step.seqList,Step.exec,Store.put,cur,rd,pay,tail,zero,u,i,t]
      congr 1
      funext j
      fin_cases j <;> rfl
    refine ⟨t,(Step.sound _ _ ev).1,⟨⟨_,part.insert nf _,?_⟩,?_⟩,?_,?_⟩
    · exact RowsAt.add (RowsAt.nil _) ng
    all_goals simp +decide [t,u,Store.put,zero]
  | @add a start prev _ j v ys rest fr =>
    let row := rayVertex prev .nil v
    let changed := rayVertex prev (.ptr i) v
    let fresh := rayVertex (.ptr j) .nil c
    let t : Mem := ⟨(u.put 2 (.ptr i)).reg,(s.heap.insert i fresh).insert j changed⟩
    have ne : i ≠ j := fun e => ng (Finmap.mem_insert.mpr (.inl e))
    have nj : j ∈ a.insert j row := Finmap.mem_insert.mpr (.inl rfl)
    have read : s.heap.lookup j = some row := part.read (Finmap.lookup_insert _)
    have ev : push.exec s = some t := by
      simp +decide [push,Step.seqList,Step.exec,Store.put,cur,rd,pay,tail,zero,new_row,
        show s.heap.keys.sup Nat.succ = i from rfl,Finmap.lookup_insert_of_ne _ ne.symm,read,
        row,extend_row,u,t,changed,fresh]
    have split := (part.insert nf fresh).insert (part.sep _ nj) changed
    rw [Finmap.insert_insert_of_ne (a.insert j (rayVertex prev .nil v)) ne,Finmap.insert_insert] at split
    have ni : i ∉ a.insert j changed := by simpa only [Finmap.mem_insert] using ng
    have path := RowsAt.add (following:=.nil) (c:=c)
      (RowsAt.add (following:=.ptr i) (c:=v) rest fr) ni
    refine ⟨t,(Step.sound _ _ ev).1,⟨⟨_,split,?_⟩,?_⟩,?_,?_⟩
    · simpa +decide [t,u,Store.put,head] using path
    all_goals simp +decide [t,u,Store.put,zero]

end Ray

end DCH.Unified.Merger.DisjointCoreFront
