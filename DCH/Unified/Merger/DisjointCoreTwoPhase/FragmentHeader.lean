module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FragmentEnd
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open FingerTree24Mut (Step fresh_notMem_heap)
open scoped Classical

/-- Field 1 of a deferred suffix holds the worklist successor until the
residual interval finishes. A prefix immediately links to the archive. -/
def destination (b : Bool) := if b then arg 2 else arg 3
def linkSource (b : Bool) := if b then arg 8 else arg 3

def cutEnd (d : BoundRec) (k : ℕ) : BoundRec := ⟨k,.equality,d.vertex,none⟩

def half (b : Bool) (d : BoundRec) (k i : ℕ) (w : Word) : TieBookWrapper.Row :=
  if b then ![.ptr d.vertex.addr,w,.ptr d.addr,.ptr k,.nil,.nil,.nil,.ptr d.addr,.ptr d.addr,.nil]
  else ![.nil,w,.ptr k,.ptr d.addr,.nil,.nil,.nil,.ptr k,.ptr i,.nil]

def putHalf (b : Bool) : Step R_tp 10 := .seqList [
  .alloc (port 9), .write (port 9) 0 (port 7), .write (port 9) 1 (port 4),
  .write (port 9) 4 (port 5), .alloc (port 10),
  .clear (port 11), .write (port 10) 0 (if b then port 5 else port 11),
  .write (port 10) 1 (slot (linkSource b)),
  .write (port 10) 2 (if b then port 8 else port 9),
  .write (port 10) 3 (if b then port 9 else port 8),
  .write (port 10) 7 (if b then port 8 else port 9),
  .write (port 10) 8 (if b then port 8 else port 10),
  .copy (port 10) (slot (destination b))]

variable {s : State} {d : BoundRec}

theorem putHalf_runs (b : Bool) (ptr : s.reg (port 8) = .ptr d.addr)
    (cache : s.reg (port 4) = .ptr d.vertex.cache) (addr : s.reg (port 5) = .ptr d.vertex.addr)
    (code : s.reg (port 7) = .scalar 0) :
    ∃ t k i, let g := s.heap.insert k (boundRow (cutEnd d k))
      ((putHalf b).toRoutine (port 27)).Runs s t 25 (s.size+2) ∧
      k ∉ s.heap ∧ i ∉ g ∧ t.heap = g.insert i (half b d k i (saved s (linkSource b))) ∧
      t.reg (port 0) = s.reg (port 0) ∧
      saved t = Function.update (saved s) (destination b) (.ptr i) := by
  let k := s.heap.keys.sup Nat.succ
  let g := s.heap.insert k (boundRow (cutEnd d k))
  let i := g.keys.sup Nat.succ
  let u := ((s.put (port 9) (.ptr k)).put (port 10) (.ptr i)).put (port 11) .nil
  let t : State := ⟨(u.put (slot (destination b)) (.ptr i)).reg,
    g.insert i (half b d k i (saved s (linkSource b)))⟩
  have cut : Function.update (Function.update (Function.update (fun _ : Fin 10 => Word.nil)
      0 (.scalar 0)) 1 (.ptr d.vertex.cache)) 4 (.ptr d.vertex.addr) = boundRow (cutEnd d k) := by
    funext j;fin_cases j <;> rfl
  have ev : (putHalf b).exec s = some t := by
    cases b <;> simp +decide [putHalf,Step.seqList,Step.exec,Store.put,ptr,cache,addr,code,
      t,u,i,g,k,cut] <;> congr 1 <;> funext j <;> fin_cases j <;> rfl
  refine ⟨t,k,i,(Step.sound _ _ ev).1,fresh_notMem_heap _,fresh_notMem_heap _,rfl,?_,?_⟩
  · simp +decide [t,u,Store.put,(apart _ _).symm]
  funext j
  by_cases e : j = destination b
  · subst j;rw [Function.update_self];exact Function.update_self ..
  have ne : slot j ≠ slot (destination b) := fun h => e (Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
  rw [Function.update_of_ne e]
  change t.reg (slot j) = s.reg (slot j)
  simp [t,u,Store.put,ne,apart]

end DCH.Unified.Merger.DisjointCoreTwoPhase.Crossing
