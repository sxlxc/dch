module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Middle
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

/-- The archive links of a working open tree hold its two fingers.
Port 26 holds the worklist. Push the right child first for left-first processing. -/
def push (high : Bool) : Splitter.Micro := .seqList [
  .alloc 18,.write 18 0 (if high then 24 else 8),.write 18 1 (if high then 25 else 9),
  .write 18 2 (if high then 10 else 23),.write 18 3 (if high then 23 else 11),
  .write 18 4 (if high then 0 else 7),.write 18 6 17,
  .write 18 7 12,.write 18 8 13,
  .write 18 9 26,.copy 18 26]

def child (high : Bool) (z : SiteData) (d : BoundRec) (k : ℕ) : SiteData :=
  {z with
    addr := k, lo := if high then z.lo else d, hi := if high then d else z.hi,
    owner := none, closed := false}

def row (high : Bool) (s : Splitter.Mem) (z : SiteData) :=
  siteRow z (s.reg (if high then 24 else 8)) (s.reg (if high then 25 else 9))
    (s.reg 12) (s.reg 13) (s.reg 26)

structure Ports (s : Splitter.Mem) (high : Bool) (z : SiteData) : Prop where
  outer : s.reg (if high then 10 else 11) = .ptr (boundary z (!high)).addr
  tree : s.reg (if high then 0 else 7) = z.handle
  flags : s.reg 17 = {z with closed := false}.flags

def Kept (s t : Splitter.Mem) := ∀ k : Fin 32, (k.val < 18 ∨ 24 ≤ k.val) → k ≠ 26 →
  t.reg k = s.reg k

variable {s t : Splitter.Mem} {high : Bool} {z : SiteData} {d : BoundRec} {v n : Loc}

theorem Ports.keep (r : Ports s high z) (k : Kept s t) : Ports t high z := by
  obtain ⟨x,y,q⟩ := r
  cases high <;> constructor <;> rw [k _ (by decide) (by decide)] <;> assumption

theorem push_runs (r : Ports s high z) (ptr : s.reg 23 = .ptr d.addr) :
    ∃ t i, ((push high).toRoutine 27).Runs s t 21 (s.size+1) ∧
      Kept s t ∧ t.reg 26 = .ptr i ∧ i ∉ s.heap ∧
      t.heap = s.heap.insert i (row high s (child high z d i)) := by
  let i := s.heap.keys.sup Nat.succ
  let u : Splitter.Mem := ⟨((s.put 18 (.ptr i)).put 26 (.ptr i)).reg,
    s.heap.insert i (row high s (child high z d i))⟩
  obtain ⟨e,root,flag⟩ := r
  have ev : (push high).exec s = some u := by
    cases high <;> simp only [Bool.false_eq_true,ite_true,ite_false] at root e <;>
      simp +decide [push,Step.seqList,Step.exec,Store.put,ptr,e,root,flag,u,i] <;>
      congr 1 <;> funext k <;> fin_cases k <;> rfl
  refine ⟨u,i,(Step.sound _ _ ev).1,?_,rfl,fresh_notMem_heap _,rfl⟩
  intro k h ne
  simp [u,Store.put,ne,show k ≠ 18 by omega]

def make (high : Bool) : Splitter.Code :=
  .seq 27 ((middle high).toRoutine 27) ((push high).toRoutine 27)

structure Built (s t : Splitter.Mem) (high : Bool) (z : SiteData) (v n : Loc)
    (i j k : ℕ) : Prop where
  fresh : i ∉ s.heap
  freshBound : j ∉ s.heap.insert i (lineRow (edge high v n i))
  freshHeader : k ∉ BoundHeap s.heap high v n (s.reg (if high then 12 else 13)) i j
  heap : t.heap = (BoundHeap s.heap high v n (s.reg (if high then 12 else 13)) i j).insert k
    (row high s (child high z (pending high v n i j) k))
  head : t.reg 26 = .ptr k
  kept : Kept s t
  frame : Seed.Contains s.heap t.heap

theorem make_runs (r : Ports s high z) (pivot : s.reg 3 = .ptr v.cache)
    (face : Shadow.Facing s.heap (!high) v (some n)) :
    ∃ t i j k, (make high).Runs s t 47 (s.size+3) ∧ Built s t high z v n i j k := by
  obtain ⟨u,i,j,one,fixed,ptr,heap,fr,fj,inc⟩ := middle_runs pivot face
  have keep : Kept s u := fun k h _ => fixed k h
  obtain ⟨t,k,two,rest,head,fk,h⟩ := push_runs (r.keep keep) (d:=pending high v n i j) ptr
  have eq (y) : row high u y = row high s y := by
    unfold row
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

end Divide

end DCH.Unified.Merger.DisjointCoreTwoPhase
