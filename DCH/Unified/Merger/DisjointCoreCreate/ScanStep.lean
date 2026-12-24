module
public import DCH.Unified.Merger.DisjointCoreCreate.Stacks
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

namespace Sweep
variable {s : Mem} {h : Heap} {xs ys : List Loc} {p q r : Loc}

def commit : Micro := .seqList [.read 2 9 0,.write 2 9 1,.copy 2 1,.copy 0 2]
def discard : Micro := .seq (.write 1 9 8) (.copy 3 1)
def fetch : Micro := .seqList [.read 2 2 4,.read 1 2 5,.read 3 2 6]

theorem commit_runs (a : At s h (p::xs) ys) (ok : Valid h (p::xs) ys) :
    ∃ t, Run (lift (commit.toRoutine 8)) s t 7 s.size ∧ At t h xs (p::ys) := by
  obtain ⟨u,_,_,old,new⟩ := ok.left
  let t : Mem := ⟨(((s.put 0 (first xs)).put 1 (.ptr p.addr)).put 2 (first xs)).reg,
    spans h xs (p::ys)⟩
  have cur : s.reg 2 = .ptr p.addr := a.input
  have ev : commit.exec s = some t := by
    simp +decide [commit,Step.exec,Step.seqList,Store.put,cur,a.stack,a.heap,old,t,new]
  exact ⟨t,bank (Step.sound _ _ ev).1,rfl,by simp [t,Store.put],
    by simp +decide [t,Store.put];rfl,by simp +decide [t,Store.put,a.nil],
    by simp +decide [t,Store.put,a.lt]⟩

theorem discard_runs (a : At s h xs (q::ys)) (ok : Valid h xs (q::ys))
    (n : s.reg 3 = first ys) :
    ∃ t, Run (lift (discard.toRoutine 8)) s t 3 s.size ∧ At t h xs ys := by
  obtain ⟨u,lk,_,nil,back⟩ := ok.right
  let t : Mem := ⟨(s.put 1 (first ys)).reg,spans h xs ys⟩
  have cur : s.reg 1 = .ptr q.addr := a.stack
  have ev : discard.exec s = some t := by
    have e : Function.update u 9 Word.nil = u := by rw [← nil,Function.update_eq_self]
    simp +decide [discard,Step.exec,Store.put,cur,n,a.nil,a.heap,lk,t,e,back]
  exact ⟨t,bank (Step.sound _ _ ev).1,rfl,by simp +decide [t,Store.put,a.input],
    by simp [t,Store.put],by simp +decide [t,Store.put,a.nil],by simp +decide [t,Store.put,a.lt]⟩

theorem peek (a : At s h xs (q::ys)) (ok : Valid h xs (q::ys)) :
    ∃ t, Run (lift (rRead 1 9 3)) s t 1 s.size ∧ At t h xs (q::ys) ∧ t.reg 3 = first ys := by
  obtain ⟨u,lk,_⟩ := ok.right
  rw [← a.heap] at lk
  have cur : s.reg 1 = .ptr q.addr := a.stack
  refine ⟨_,bank (rRead_runs s 1 9 3 cur lk),⟨a.heap,?_,?_,?_,?_⟩,?_⟩
  all_goals simp +decide [Store.put,a.input,a.stack,a.nil,a.lt]

def test := seq (lift (fetch.toRoutine 8)) (orient 4 5 6 0)

theorem test_runs (a : At s h (p::xs) (q::r::ys)) (ok : Valid h (p::xs) (q::r::ys))
    (n : s.reg 3 = .ptr r.addr) :
    ∃ t, Run test s t (5+1+(predClock polyOrient+21)) s.size ∧
      At t h (p::xs) (q::r::ys) ∧ t.reg 3 = .ptr r.addr ∧
      t.reg 0 = value (MergerInit.turn p.point q.point r.point) := by
  obtain ⟨u,_,hp,old,_⟩ := ok.left
  obtain ⟨v,lq,hq,_⟩ := ok.right
  obtain ⟨w,lr,hr,_⟩ := ok.pop.right
  have ne : r.addr ≠ q.addr := fun e =>
    (List.nodup_cons.mp ok.parts.2.1).1 (e ▸ List.mem_cons_self)
  have link : s.heap.lookup r.addr = some (Function.update w 9 (first ys)) := by
    rw [a.heap,spans,wire,updField_lookup_ne _ _ (by simpa using Ne.symm ne)]
    exact lr
  have rd : s.heap.lookup p.addr = some (Function.update u 9 (first xs)) := by
    rw [a.heap,old,Finmap.lookup_insert]
  rw [← a.heap] at lq
  let t := ((s.put 4 (.ptr p.cache)).put 5 (.ptr q.cache)).put 6 (.ptr r.cache)
  have ev : fetch.exec s = some t := by
    have c : s.reg 2 = .ptr p.addr := a.input
    have d : s.reg 1 = .ptr q.addr := a.stack
    simp +decide [fetch,Step.exec,Step.seqList,Store.put,t,c,d,n,rd,lq,link,hp,hq,hr]
  have begin_ : Run (lift (fetch.toRoutine 8)) s t 5 s.size := bank (Step.sound _ _ ev).1
  have mid : At t h (p::xs) (q::r::ys) := by
    refine ⟨a.heap,?_,?_,?_,?_⟩ <;> simp +decide [t,Store.put,a.input,a.stack,a.nil,a.lt]
  have x := ok.cache mid (v:=p) (i:=4) (by simp) (by simp +decide [t,Store.put])
  have y := ok.cache mid (v:=q) (i:=5) (by simp) (by simp +decide [t,Store.put])
  have z := ok.cache mid (v:=r) (i:=6) (by simp) (by simp [t,Store.put])
  refine ⟨_,(begin_.then (orient_runs 0 x y z)).mono le_rfl (max_le le_rfl le_rfl),
    ⟨a.heap,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals simp +decide [t,Store.put,a.input,a.stack,a.nil,a.lt,n]

end Sweep

end DCH.Unified.Merger.DisjointCoreCreate
