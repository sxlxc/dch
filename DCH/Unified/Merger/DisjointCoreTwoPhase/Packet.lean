module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Banks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Item Step)
open DCH.Unified.JoinDelete (repeatWhileNeq whileNeq_done whileNeq_step)
open Splitter (Packet values firstPtr)
namespace Candidate

/-- Enumerate a clipped segment backwards. The endpoint at stop is excluded. -/
inductive Segment (f : Heap) (stop : Word) : Word → List Loc → Prop
  | done : Segment f stop stop []
  | step {i : ℕ} {p : Word} {r : TieBookWrapper.Row} {v : Loc} {vs : List Loc}
      (ne : Word.ptr i ≠ stop) (row : f.lookup i = some r)
      (prev : r 3 = p) (point : r 2 = .ptr v.cache)
      (cache : ∃ row, f.lookup v.cache = some row ∧ row 0 = .scalar v.point.pt.1)
      (tail : Segment f stop p vs) : Segment f stop (.ptr i) (v::vs)

def entry (v : Loc) : ℝ × Word := (v.point.pt.1,.ptr v.cache)

def push : Splitter.Micro := .seqList [
  .read 0 2 2,.read 0 3 0,.read 2 0 3,.alloc 4,.write 4 7 3,
  .write 4 9 2,.write 4 1 31,.copy 4 31]

def loop : Splitter.Code := repeatWhileNeq 0 1 27 (push.toRoutine 27)
def collect : Splitter.Code := .seq 27 ((Step.clear 31).toRoutine 27) loop

variable {s : Splitter.Mem} {f g : Heap} {is : List Item} {cur stop : Word} {vs : List Loc}

theorem packet_frame (pkt : Packet f is g) : Seed.Contains f g := by
  induction pkt with
  | nil => exact fun _ _ h => h
  | @cons j _ _ _ _ fr _ _ _ _ ih =>
    intro i r lk
    have rd := ih i r lk
    have ne : i ≠ j.addr := fun eq => fr (eq ▸ Finmap.mem_of_lookup_eq_some rd)
    exact (Finmap.lookup_insert_of_ne _ ne).trans rd

theorem push_runs {i : ℕ} {p : Word} {r : TieBookWrapper.Row} {v : Loc}
    (pkt : Packet f is s.heap) (first : s.reg 31 = firstPtr is)
    (pos : s.reg 0 = .ptr i) (row : f.lookup i = some r)
      (prev : r 3 = p) (point : r 2 = .ptr v.cache)
    (cache : ∃ row, f.lookup v.cache = some row ∧ row 0 = .scalar v.point.pt.1) :
    ∃ t j, (push.toRoutine 27).Runs s t 15 (s.size+1) ∧
      Packet f (j::is) t.heap ∧ t.reg 31 = firstPtr (j::is) ∧
      t.reg 0 = p ∧ t.reg 1 = s.reg 1 ∧ (j.key,j.payload) = entry v := by
  obtain ⟨cr,read,key⟩ := cache
  let j := s.heap.keys.sup Nat.succ
  let r : TieBookWrapper.Row := Function.update (Function.update
    (Function.update (fun _ => Word.nil) 7 (.scalar v.point.pt.1)) 9 (.ptr v.cache)) 1 (firstPtr is)
  let u := ((((s.put 2 (.ptr v.cache)).put 0 p).put 3 (.scalar v.point.pt.1)).put 4
    (.ptr j)).put 31 (.ptr j)
  let t : Splitter.Mem := ⟨u.reg,s.heap.insert j r⟩
  have ev : push.exec s = some t := by
    simp +decide [push,Step.seqList,Step.exec,Store.put,first,pos,packet_frame pkt _ _ row,
      packet_frame pkt _ _ read,prev,point,key,t,u,r,j]
  exact ⟨t,⟨j,v.point.pt.1,.ptr v.cache⟩,(Step.sound _ _ ev).1,
    .cons (r:=r) pkt (FingerTree24Mut.fresh_notMem_heap _) rfl rfl rfl (by
      intro k l e;fin_cases k <;> simp +decide [r] at e ⊢),rfl,rfl,rfl,rfl⟩

theorem loop_runs (seg : Segment f stop cur vs)
    (pkt : Packet f is s.heap) (first : s.reg 31 = firstPtr is)
    (pos : s.reg 0 = cur) (last : s.reg 1 = stop) :
    ∃ t js, loop.Runs s t (17*vs.length+1) (s.size+vs.length) ∧
      Packet f js t.heap ∧ t.reg 31 = firstPtr js ∧
      values js = vs.reverse.map entry ++ values is := by
  induction seg generalizing s is with
  | done => exact ⟨s,is,whileNeq_done (pos.trans last.symm),pkt,first,rfl⟩
  | step ne row prev point cache _ ih =>
    obtain ⟨u,j,one,out,ptr,p,q,eq⟩ := push_runs pkt first pos row prev point cache
    obtain ⟨t,js,go,built,head,val⟩ := ih out ptr p (q.trans last)
    have test : s.reg 0 ≠ s.reg 1 := by rw [pos,last];exact ne
    have size := one.output_size
    refine ⟨t,js,(whileNeq_step test one go).mono (by simp;omega) (by simp;omega),built,head,?_⟩
    rw [val]
    simp [values,eq]

theorem collect_runs (seg : Segment s.heap (s.reg 1) (s.reg 0) vs) :
    ∃ t js, collect.Runs s t (17*vs.length+3) (s.size+vs.length) ∧
      Packet s.heap js t.heap ∧ t.reg 31 = firstPtr js ∧ values js = vs.reverse.map entry := by
  let u := s.put 31 .nil
  have init : ((Step.clear 31 : Splitter.Micro).toRoutine 27).Runs s u 1 s.size :=
    (Step.sound _ _ rfl).1
  obtain ⟨t,js,go,pkt,ptr,val⟩ := loop_runs (s:=u) seg .nil rfl rfl rfl
  have sz : u.size = s.size := rfl
  exact ⟨_,_,(Routine.seq_runs 27 init go).mono (by omega) (by omega),pkt,ptr,
    by simpa [values] using val⟩

end Candidate

end DCH.Unified.Merger.DisjointCoreTwoPhase
