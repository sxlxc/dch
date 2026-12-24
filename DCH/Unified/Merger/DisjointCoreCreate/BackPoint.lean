module
public import DCH.Unified.Merger.DisjointCoreCreate.BackRead
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open SymbolicCreate MergerBands.Gaps Archive Anchors
namespace Back

def pointArgs (hi : Bool) : Micro := .seqList [
  .read 1 (if hi then 5 else 7) 10,.read 1 (if hi then 6 else 8) 11,.copy 8 0,.copy 8 1,
  if hi then .copy 8 3 else .read 8 3 3,
  if hi then .read 8 1 4 else .copy 8 4,.copy 3 5,.const 2 6]

def atPoint (hi : Bool) : TieBookWrapper.Code := .seq 8 (find 1) ((pointArgs hi).toRoutine 8)

def Reads (h : Heap) (w : Word) (hi : Bool) (a : Loc) (b : Option Loc) :=
  ∃ i r, w = .ptr i ∧ h.lookup i = some r ∧ r (if hi then 5 else 7) = .ptr a.cache ∧
    r (if hi then 6 else 8) = optPtr (b.map Loc.cache)

variable {s : Mem} {p q a : Loc} {b : Option Loc} {n : ℕ}

theorem point_args (hi : Bool) (l : Link s.heap p q)
    (reads : Reads s.heap (s.reg 1) hi a b)
    (ptr : s.reg 8 = .ptr (endpoint hi p q).addr) :
    ∃ t, ((pointArgs hi).toRoutine 8).Runs s t 15 s.size ∧ t.heap = s.heap ∧
      Output t (pointSpec hi p q (some a) b) p (endpoint hi p q) (s.reg 2) := by
  obtain ⟨⟨_,lk,r⟩,_,rd,u⟩ := l
  obtain ⟨i,v,addr,lk₀,x,y⟩ := reads
  let t := (((((((s.put 10 (.ptr a.cache)).put 11 (optPtr (b.map Loc.cache))).put 0 (s.reg 8)).put 1 (s.reg 8)).put 3 (.ptr p.addr)).put 4
    (.ptr q.addr)).put 5 (.ptr p.addr)).put 6 (.scalar 2)
  have ev : (pointArgs hi).exec s = some t := by
    cases hi <;> simp at x y
    · change s.reg 8 = .ptr q.addr at ptr
      simp +decide [pointArgs,Step.seqList,Step.exec,t,Store.put,addr,lk₀,x,y,ptr,rd,u]
    change s.reg 8 = .ptr p.addr at ptr
    simp +decide [pointArgs,Step.seqList,Step.exec,t,Store.put,addr,lk₀,x,y,ptr,lk,r]
  refine ⟨t,?_,rfl,ptr,rfl,ptr,rfl,rfl,rfl,rfl,rfl,rfl⟩
  cases hi <;> exact (Step.sound _ _ ev).1

theorem point_runs (hi : Bool) (l : Link s.heap p q)
    (reads : Reads s.heap (s.reg 1) hi a b)
    (col : column s.heap (s.reg 1) (.point (endpoint hi p q).point))
    (path : Reaches s.heap (endpoint hi p q) (s.reg 0) n) :
    ∃ t, (atPoint hi).Runs s t (28*n+51) s.size ∧ t.heap = s.heap ∧
      Output t (pointSpec hi p q (some a) b) p (endpoint hi p q) (s.reg 2) := by
  obtain ⟨i,cur,r,a,lk,_,field,tag⟩ := col
  obtain ⟨u,go,h,reg,eq,_,v⟩ := find_runs cur lk field tag path
  obtain ⟨t,run,k,out⟩ := point_args hi (s:=u) (by rw [h];exact l) (by rw [h,reg];exact reads) v
  have sz : u.size = s.size := by rw [Store.size,h];rfl
  rw [eq] at out
  exact ⟨_,(Routine.seq_runs 8 go run).mono (by omega) (by omega),k.trans h,out⟩

end Back
end DCH.Unified.Merger.DisjointCoreCreate
