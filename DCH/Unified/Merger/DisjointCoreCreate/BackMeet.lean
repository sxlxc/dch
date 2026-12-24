module
public import DCH.Unified.Merger.DisjointCoreCreate.BackPoint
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

def switch : Micro := .seq (.copy 8 3) (.copy 2 0)
def meetArgs (hi : Bool) : Micro := .seqList [.copy 3 0,.copy 8 2,.copy 3 5,
  if hi then .copy 3 1 else .read 3 1 1,.copy 8 3,.read 8 1 4,.const 0 6,.clear 10,.clear 11]

def atMeet (hi : Bool) : TieBookWrapper.Code := .seq 8 (find 1)
  (.seq 8 (switch.toRoutine 8) (.seq 8 (find 3) ((meetArgs hi).toRoutine 8)))

variable {s : Mem} {p q v b : Loc} {n m : ℕ}

theorem meet_args (hi : Bool) (l : Link s.heap p q) (r : Link s.heap v b)
    (ptr : s.reg 3 = .ptr p.addr) (other : s.reg 8 = .ptr v.addr) :
    ∃ t, ((meetArgs hi).toRoutine 8).Runs s t 17 s.size ∧ t.heap = s.heap ∧
      Output t (meetSpec hi p q v b) p p (.ptr v.addr) := by
  obtain ⟨⟨_,lk,a⟩,_⟩ := l
  obtain ⟨⟨_,rd,c⟩,_⟩ := r
  let t := ((((((((s.put 0 (.ptr p.addr)).put 2 (.ptr v.addr)).put 5 (.ptr p.addr)).put
    1 (.ptr (endpoint hi p q).addr)).put 3 (.ptr v.addr)).put 4 (.ptr b.addr)).put 6 (.scalar 0)).put 10 .nil).put 11 .nil
  have ev : (meetArgs hi).exec s = some t := by
    cases hi
    · simp +decide [meetArgs,Step.seqList,Step.exec,t,Store.put,ptr,other,rd,c,lk,a,endpoint]
    simp +decide [meetArgs,Step.seqList,Step.exec,t,Store.put,ptr,other,rd,c,endpoint]
  refine ⟨t,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  cases hi <;> exact (Step.sound _ _ ev).1

theorem meet_runs (hi : Bool) (l : Link s.heap p q) (r : Link s.heap v b)
    (col : column s.heap (s.reg 1) (.meet p.point q.point v.point b.point))
    (left : Reaches s.heap p (s.reg 0) n) (right : Reaches s.heap v (s.reg 2) m) :
    ∃ t, (atMeet hi).Runs s t (28*(n+m)+93) s.size ∧ t.heap = s.heap ∧
      Output t (meetSpec hi p q v b) p p (.ptr v.addr) := by
  obtain ⟨i,cur,z,a,_,j,_,lk,_,f,_,g,_,ta,_,tj,_⟩ := col
  obtain ⟨u,one,h,c,e,_,hit⟩ := find_runs cur lk f ta left
  let y := (u.put 3 (u.reg 8)).put 0 (u.reg 2)
  have two : (switch.toRoutine 8).Runs u y 3 u.size := (Step.sound _ _ rfl).1
  have eq : y.heap = s.heap := h
  have path : Reaches y.heap v (y.reg 0) m := by
    rw [eq,show y.reg 0 = s.reg 2 from e];exact right
  obtain ⟨w,three,hp,_,_,save,other⟩ := find_runs (s:=y) (c.trans cur)
    (by rw [eq];exact lk) g (by rw [eq];exact tj) path
  have k := hp.trans eq
  obtain ⟨t,four,fin,out⟩ := meet_args hi (s:=w) (by rw [k];exact l)
    (by rw [k];exact r) (save.trans hit) other
  have su : u.size = s.size := by rw [Store.size,h];rfl
  have sy : y.size = u.size := rfl
  have sw : w.size = s.size := by rw [Store.size,k];rfl
  exact ⟨_,(Routine.seq_runs 8 one (Routine.seq_runs 8 two (Routine.seq_runs 8 three four))).mono
    (by omega) (by omega),fin.trans k,out⟩

end Back
end DCH.Unified.Merger.DisjointCoreCreate
