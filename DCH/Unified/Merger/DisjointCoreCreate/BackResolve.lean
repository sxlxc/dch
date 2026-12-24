module
public import DCH.Unified.Merger.DisjointCoreCreate.BackMeet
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

def probe : Micro := .seq (.read 1 0 10) (.const 0 11)
def resolve (hi : Bool) : TieBookWrapper.Code := .seq 8 (probe.toRoutine 8)
  (.branch (.equal 10 11) (atPoint hi) (atMeet hi))

inductive Request (s : Mem) (hi : Bool) : SymX → EndSpec → Loc → Loc → Word → ℕ → Prop
  | origin {p q n a b} (saved : Reads s.heap (s.reg 1) hi a b) (row : Link s.heap p q)
      (path : Reaches s.heap (endpoint hi p q) (s.reg 0) n) :
      Request s hi (.point (endpoint hi p q).point) (pointSpec hi p q (some a) b) p (endpoint hi p q) (s.reg 2) n
  | gate {p q v b n m} (row : Link s.heap p q) (other : Link s.heap v b)
      (l : Reaches s.heap p (s.reg 0) n) (r : Reaches s.heap v (s.reg 2) m) :
      Request s hi (.meet p.point q.point v.point b.point) (meetSpec hi p q v b) p p (.ptr v.addr) (n+m)

variable {s : Mem} {hi : Bool} {z : SymX} {a : EndSpec} {p v : Loc} {w : Word} {n : ℕ}

theorem resolve_runs (c : column s.heap (s.reg 1) z) (data : Request s hi z a p v w n) :
    ∃ t, (resolve hi).Runs s t (28*n+98) s.size ∧ t.heap = s.heap ∧ Output t a p v w := by
  obtain ⟨i,ptr,col⟩ := c
  have flag {r : Row} (lk : s.heap.lookup i = some r) (x : ℝ) (val : r 0 = .scalar x) :
      (probe.toRoutine 8).Runs s ((s.put 10 (.scalar x)).put 11 (.scalar 0)) 3 s.size := by
    exact (Step.sound _ _ (by simp +decide [probe,Step.exec,ptr,lk,val])).1
  cases data with
  | origin saved row path =>
    let u := (s.put 10 (.scalar 0)).put 11 (.scalar 0)
    have h : (Comparison.equal 10 11).target u = some true := by
      simp +decide [Comparison.target,u,Store.put]
    obtain ⟨t,go,hp,out⟩ := point_runs (s:=u) hi row saved ⟨i,ptr,col⟩ path
    obtain ⟨_,_,lk,tag,_⟩ := col
    exact ⟨_,(Routine.seq_runs 8 (flag lk 0 tag) (Routine.branch_runs (Q:=atMeet hi) h go)).mono
      (by omega) (max_le le_rfl (max_le le_rfl le_rfl)),hp,out⟩
  | gate row other l r =>
    let u := (s.put 10 (.scalar 1)).put 11 (.scalar 0)
    have h : (Comparison.equal 10 11).target u = some false := by
      simp +decide [Comparison.target,u,Store.put]
    obtain ⟨t,go,hp,out⟩ := meet_runs (s:=u) hi row other ⟨i,ptr,col⟩ l r
    obtain ⟨_,_,_,_,_,lk,tag,_⟩ := col
    exact ⟨_,(Routine.seq_runs 8 (flag lk 1 tag) (Routine.branch_runs (P:=atPoint hi) h go)).mono
      (by omega) (max_le le_rfl (max_le le_rfl le_rfl)),hp,out⟩

end Back
end DCH.Unified.Merger.DisjointCoreCreate
