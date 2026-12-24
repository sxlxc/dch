module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Candidate
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Close
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Step)
open SplitterIO (allBoth)

def arg (j : Fin 10) : Fin R_core := Fin.castLE hregs j

namespace Candidate

def closedCode (pol : Bool) : ℝ := (pol.toNat + 2*true.toNat + 4*false.toNat + 8*false.toNat : ℕ)
def openCode (pol : Bool) : ℝ := (pol.toNat + 2*false.toNat + 4*false.toNat + 8*false.toNat : ℕ)

def header (pol : Bool) (i : ℕ) (a b : BoundRec) (vs : List Loc) (root : Word) (q : ℕ) (g : Heap) :
    SiteData := ⟨i,a,b,root,vs,keys vs,q,g,none,pol,true,false,false⟩

/-- Saved slots 0 through 4 hold the bounds, the two outer cursors
and the old worklist. Port 1 receives the new worklist head. -/
def pushSite (pol : Bool) : Step R_tp 10 := .seqList [
  .alloc (port 1),.const (closedCode pol) (port 2),
  .write (port 1) 2 (slot (arg 0)),.write (port 1) 3 (slot (arg 1)),
  .write (port 1) 4 (port 0),.write (port 1) 6 (port 2),
  .write (port 1) 7 (slot (arg 2)),.write (port 1) 8 (slot (arg 3)),
  .write (port 1) 9 (slot (arg 4))]

variable {s : State} {a b : BoundRec} {vs : List Loc}

def workRow (z : SiteData) (s : State) :=
  siteRow z .nil .nil (saved s (arg 2)) (saved s (arg 3)) (saved s (arg 4))

theorem pushSite_runs (pol : Bool) (lo : saved s (arg 0) = .ptr a.addr)
    (hi : saved s (arg 1) = .ptr b.addr) (vs : List Loc) (q : ℕ) (g : Heap) :
    ∃ t i, let z := header pol i a b vs ((low s).reg 0) q g
      ((pushSite pol).toRoutine (port 27)).Runs s t 17 (s.size+1) ∧
      i ∉ s.heap ∧ t.heap = s.heap.insert i (workRow z s) ∧
      t.reg (port 1) = .ptr i ∧ saved t = saved s := by
  let i := s.heap.keys.sup Nat.succ
  let z := header pol i a b vs ((low s).reg 0) q g
  let t : State := ⟨((s.put (port 1) (.ptr i)).put (port 2) (.scalar (closedCode pol))).reg,
    s.heap.insert i (workRow z s)⟩
  have e : port 1 ≠ port 2 := fun eq => (by decide : (1:ℕ) ≠ 2) (congrArg Fin.val eq)
  have d : port 0 ≠ port 1 := fun eq => (by decide : (0:ℕ) ≠ 1) (congrArg Fin.val eq)
  have f : port 0 ≠ port 2 := fun eq => (by decide : (0:ℕ) ≠ 2) (congrArg Fin.val eq)
  change s.reg (slot (arg 0)) = _ at lo
  change s.reg (slot (arg 1)) = _ at hi
  have ev : (pushSite pol).exec s = some t := by
    simp [pushSite,Step.seqList,Step.exec,Store.put,apart,e,d,f,lo,hi,t,i]
    congr 1
    funext j
    fin_cases j <;> rfl
  refine ⟨t,i,(Step.sound _ _ ev).1,FingerTree24Mut.fresh_notMem_heap _,rfl,
    by simp [t,Store.put,e],?_⟩
  funext j
  change t.reg (slot j) = _
  simp [t,Store.put,apart];rfl

def candidateRoutine (pol : Bool) : Machine := .seq (port 27) candidateTreeRoutine ((pushSite pol).toRoutine (port 27))

theorem candidateRoutine_runs (pol : Bool) (lo : saved s (arg 0) = .ptr a.addr)
    (hi : saved s (arg 1) = .ptr b.addr)
    (seg : Segment s.heap ((low s).reg 1) ((low s).reg 0) vs.reverse)
    (ord : (keys vs).Pairwise (· < ·)) :
    ∃ t z w, (candidateRoutine pol).Runs s t w (s.size+2*vs.length+3) ∧
      t.reg (port 1) = .ptr z.addr ∧ saved t = saved s ∧
      t.heap = (z.storage ∪ s.heap).insert z.addr (workRow z s) ∧
      z.storage.Disjoint s.heap ∧ z.addr ∉ z.storage ∪ s.heap ∧
      z.lo = a ∧ z.hi = b ∧ z.inner = vs ∧ z.closed ∧ z.polarity = pol ∧
      z = header pol z.addr a b vs z.handle z.splitterPhi z.storage ∧
      fastSplitter.closed z.handle z.entries (allBoth _) z.splitterPhi z.storage ∧
      w + siteReserve z ≤ (treeRate+17)*(1+vs.length) + 18 := by
  obtain ⟨u,q,g,k,one,keep,sp,tree,fee⟩ := candidateTreeRoutine_runs seg ord
  obtain ⟨t,i,two,fr,h,ptr,bank⟩ := pushSite_runs pol (s:=u) (by rw [keep];exact lo)
    (by rw [keep];exact hi) vs q g
  let z := header pol i a b vs ((low u).reg 0) q g
  have row : workRow z u = workRow z s := by unfold workRow;rw [keep]
  have size := one.output_size
  change t.heap = u.heap.insert i (workRow z u) at h
  rw [row,sp.eq] at h
  rw [sp.eq] at fr
  refine ⟨t,z,_,(Routine.seq_runs (port 27) one two).mono le_rfl (by omega),
    ptr,bank.trans keep,h,sp.sep,fr,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · have eq : z.entries = vs.map entry := entries_eq vs
    rw [eq];exact tree
  change k+1+17+(rate_sp*q+I_walk*vs.length) ≤ _
  omega

end Candidate

end DCH.Unified.Merger.DisjointCoreTwoPhase
