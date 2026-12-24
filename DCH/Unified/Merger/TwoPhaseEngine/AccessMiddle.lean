module
public import DCH.Unified.Merger.TwoPhaseEngine.AccessReads
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Access
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase CertRefine
open TieBookWrapper (Heap Row Split)
open scoped Classical

open FingerTree24Mut (Step fresh_notMem_heap)
open Divide

variable {s : Splitter.Mem} {high : Bool} {v n : Loc}

theorem middle_runs (pivot : s.reg 3 = .ptr v.cache)
    (face : Facing s.heap (!high) v (some n)) :
    ∃ t i j, let stop := s.reg (if high then 12 else 13)
      ((middle high).toRoutine 27).Runs s t 25 (s.size+2) ∧
      Fixed s t ∧ t.reg 23 = .ptr j ∧
      t.heap = BoundHeap s.heap high v n stop i j ∧
      i ∉ s.heap ∧ j ∉ s.heap.insert i (lineRow (edge high v n i)) ∧
      Seed.Contains s.heap t.heap := by
  obtain ⟨c,⟨r,rd,p⟩,more⟩ := face
  obtain ⟨_,a,lk,y⟩ := more n rfl
  let i := s.heap.keys.sup Nat.succ
  let l := edge high v n i
  let j := (s.heap.insert i (lineRow l)).keys.sup Nat.succ
  let u := (((s.put 18 (.ptr v.addr)).put 19 (.ptr n.addr)).put 20 (.ptr n.cache))
  let t : Splitter.Mem := ⟨(((u.put 21 (.ptr i)).put 22 (.scalar Kind.awaiting.code)).put
    23 (.ptr j)).reg,BoundHeap s.heap high v n (s.reg (if high then 12 else 13)) i j⟩
  obtain ⟨_,cache,_,_,_,addr⟩ := c
  have ptr : r (if high then 1 else 3) = .ptr n.addr := by cases high <;> exact p
  have ln : Function.update (Function.update (fun _ : Fin 10 => Word.nil) 0
      (if high then .ptr v.cache else .ptr n.cache)) 1
      (if high then .ptr n.cache else .ptr v.cache) = lineRow l := by
    cases high <;> funext k <;> fin_cases k <;> rfl
  have ev : (middle high).exec s = some t := by
    cases high <;> simp only [Bool.false_eq_true,ite_true,ite_false] at ptr ln <;>
      simp +decide [middle,Step.seqList,Step.exec,Store.put,pivot,cache,addr,rd,ptr,lk,y,
        t,u,BoundHeap,show s.heap.keys.sup Nat.succ = i from rfl,ln,j,l] <;>
      congr 1 <;> funext k <;> fin_cases k <;> rfl
  have fr : i ∉ s.heap := fresh_notMem_heap _
  have fj : j ∉ s.heap.insert i (lineRow l) := fresh_notMem_heap _
  refine ⟨t,i,j,(Step.sound _ _ ev).1,?_,rfl,rfl,fr,fj,?_⟩
  · intro k h
    simp [t,u,Store.put,show k ≠ 18 by omega,show k ≠ 19 by omega,show k ≠ 20 by omega,
      show k ≠ 21 by omega,show k ≠ 22 by omega,show k ≠ 23 by omega]
  exact fun a r h => include_insert fj _ _ _ (include_insert fr _ a r h)

theorem make_runs (r : Ports s high z) (pivot : s.reg 3 = .ptr v.cache)
    (face : Facing s.heap (!high) v (some n)) :
    ∃ t i j k, (make high).Runs s t 47 (s.size+3) ∧ Built s t high z v n i j k := by
  obtain ⟨u,i,j,one,fixed,ptr,heap,fr,fj,inc⟩ := Access.middle_runs pivot face
  have keep : Kept s u := fun k h _ => fixed k h
  obtain ⟨t,k,two,rest,head,fk,h⟩ := push_runs (r.keep keep) (d:=pending high v n i j) ptr
  have eq (y) : row high u y = row high s y := by
    unfold Divide.row
    cases high <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;>
      rw [fixed _ (by decide),fixed _ (by decide),fixed _ (by decide),fixed _ (by decide),
        fixed _ (by decide)]
  have frame : Seed.Contains s.heap t.heap := by
    rw [h]
    exact fun a x m => include_insert fk _ a x (inc _ _ m)
  rw [heap] at fk
  rw [heap,eq] at h
  exact ⟨t,i,j,k,(Routine.seq_runs 27 one two).mono le_rfl (by have := one.output_size;omega),
    fr,fj,fk,h,head,fun a x y => (rest a x y).trans (keep a x y),frame⟩

end DCH.Unified.Merger.TwoPhaseEngine.Access
