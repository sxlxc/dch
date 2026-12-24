module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Probe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Step fresh_notMem_heap)
namespace Divide

/-- The pivot is the query payload in port 3. A left child needs its
right-going incident edge extended to the left, and vice versa. -/
def middle (high : Bool) : Splitter.Micro := .seqList [
  .read 3 6 18,.read 18 (if high then 1 else 3) 19,.read 19 2 20,
  .alloc 21,.write 21 0 (if high then 3 else 20),.write 21 1 (if high then 20 else 3),
  .const Kind.awaiting.code 22,.alloc 23,.write 23 0 22,.write 23 1 3,
  .write 23 2 21,.write 23 3 (if high then 12 else 13),.write 23 4 18]

def edge (high : Bool) (v n : Loc) (i : ℕ) : Line :=
  ⟨i,if high then v else n,if high then n else v,none,none,none⟩

def pending (high : Bool) (v n : Loc) (i j : ℕ) : BoundRec :=
  ⟨j,.awaiting,v,some (edge high v n i)⟩

def Fixed (s t : Splitter.Mem) := ∀ i : Fin 32, (i.val < 18 ∨ 24 ≤ i.val) → t.reg i = s.reg i

theorem Fixed.trans {s t u} (a : Fixed s t) (b : Fixed t u) : Fixed s u :=
  fun i h => (b i h).trans (a i h)

def BoundHeap (h : Heap) (high : Bool) (v n : Loc) (stop : Word) (i j : ℕ) :=
  (h.insert i (lineRow (edge high v n i))).insert j (boundRow (pending high v n i j) stop)

theorem include_insert {h : Heap} {a : ℕ} (fresh : a ∉ h) (row : TieBookWrapper.Row) :
    Seed.Contains h (h.insert a row) := by
  intro i r lk
  have ne : i ≠ a := fun e => fresh (e ▸ Finmap.mem_of_lookup_eq_some lk)
  exact (Finmap.lookup_insert_of_ne _ ne).trans lk

variable {s : Splitter.Mem} {high : Bool} {v n : Loc}

theorem middle_runs (pivot : s.reg 3 = .ptr v.cache)
    (face : Shadow.Facing s.heap (!high) v (some n)) :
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
  have addr : cached v 6 = .ptr v.addr := rfl
  have ptr : r (if high then 1 else 3) = .ptr n.addr := by cases high <;> exact p
  have ln : Function.update (Function.update (fun _ : Fin 10 => Word.nil) 0
      (if high then .ptr v.cache else .ptr n.cache)) 1
      (if high then .ptr n.cache else .ptr v.cache) = lineRow l := by
    cases high <;> funext k <;> fin_cases k <;> rfl
  have ev : (middle high).exec s = some t := by
    unfold Shadow.Cache at c
    cases high <;> simp only [Bool.false_eq_true,ite_true,ite_false] at ptr ln <;>
      simp +decide [middle,Step.seqList,Step.exec,Store.put,pivot,c,addr,rd,ptr,lk,y,
        t,u,BoundHeap,show s.heap.keys.sup Nat.succ = i from rfl,ln,j,l] <;>
      congr 1 <;> funext k <;> fin_cases k <;> rfl
  have fr : i ∉ s.heap := fresh_notMem_heap _
  have fj : j ∉ s.heap.insert i (lineRow l) := fresh_notMem_heap _
  refine ⟨t,i,j,(Step.sound _ _ ev).1,?_,rfl,rfl,fr,fj,?_⟩
  · intro k h
    simp [t,u,Store.put,show k ≠ 18 by omega,show k ≠ 19 by omega,show k ≠ 20 by omega,
      show k ≠ 21 by omega,show k ≠ 22 by omega,show k ≠ 23 by omega]
  exact fun a r h => include_insert fj _ _ _ (include_insert fr _ a r h)

end Divide

end DCH.Unified.Merger.DisjointCoreTwoPhase
