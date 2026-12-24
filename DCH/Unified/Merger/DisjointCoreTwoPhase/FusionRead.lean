module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FusionTape
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Item Step)
open FingerTree24SplitJoin (Rep)
open SplitterIO (Entries)
open Splitter (Packet values firstPtr)
open DCH.Unified.JoinDelete
open Candidate
namespace Fusion

def fetchA : Splitter.Micro := .seqList [
  .read 0 9 2,.read 0 0 24,.read 0 1 25,.read 0 2 10,.read 0 3 11,
  .read 0 5 31,.read 2 5 12,.read 2 6 13]

def fetchB : Splitter.Micro := .seqList [.read 2 0 8,.read 2 1 9,
  .read 2 2 14,.read 2 3 15,.read 2 4 7,.read 2 7 16,.read 2 8 17,
  .read 2 9 18,.read 0 4 3,.free 2,.free 0,.copy 3 0]

def fetch : Splitter.Code := .seq 27 (fetchA.toRoutine 27) (fetchB.toRoutine 27)

structure Headers (s u : Splitter.Mem) (j : Job) (w : Word) : Prop where
  prev : u.reg 1 = s.reg 1
  lo : u.reg 10 = .ptr j.lo.addr
  hi : u.reg 11 = .ptr j.hi.addr
  first : u.reg 12 = j.first
  stop : u.reg 13 = j.stop
  left : u.reg 14 = .ptr j.revLo.addr
  right : u.reg 15 = .ptr j.revHi.addr
  l : u.reg 16 = j.startL
  r : u.reg 17 = j.startR
  tail : u.reg 18 = w

variable {s : Splitter.Mem} {j : Job} {i n : ℕ} {w : Word} {v g f : Heap}

theorem fetch_runs (cur : s.reg 0 = .ptr i)
    (hp : s.heap = (v.insert i (j.a n)).insert n (j.b w)) (fi : i ∉ v)
    (fn : n ∉ v.insert i (j.a n)) (ok : j.Valid) (pkt : Packet f j.mid g)
    (sp : Split v j.parts g) :
    ∃ u, fetch.Runs s u 39 s.size ∧ Headers s u j w ∧
      Pair u j.left.items j.right.items j.left.phi j.right.phi
        j.left.heap j.right.heap g f j.mid := by
  have ne : i ≠ n := fun eq => fn (Finmap.mem_insert.mpr (.inl eq.symm))
  have a : s.heap.lookup i = some (j.a n) := by
    rw [hp,Finmap.lookup_insert_of_ne _ ne,Finmap.lookup_insert]
  have b : s.heap.lookup n = some (j.b w) := by rw [hp,Finmap.lookup_insert]
  have del : s.heap.erase n = v.insert i (j.a n) := by rw [hp,rows_erase_insert_of_notMem fn]
  have key : j.a n 9 = .ptr n := rfl
  let x := ((((s.put 2 (.ptr n)).put 24 j.left.first).put 25 j.left.last).put
    10 (.ptr j.lo.addr)).put 11 (.ptr j.hi.addr)
  let m := ((x.put 31 (firstPtr j.mid)).put 12 j.first).put 13 j.stop
  have ev : fetchA.exec s = some m := by
    simp +decide [fetchA,Step.seqList,Step.exec,Store.put,cur,a,key,b,m,x]
    rfl
  have pos : m.reg 0 = .ptr i := cur
  have addr : m.reg 2 = .ptr n := rfl
  let y := (m.put 8 j.right.first).put 9 j.right.last
  let z := ((((y.put 14 (.ptr j.revLo.addr)).put 15 (.ptr j.revHi.addr)).put
    7 j.right.root).put 16 j.startL).put 17 j.startR
  let u : Splitter.Mem := ⟨(((z.put 18 w).put 3 j.left.root).put 0 j.left.root).reg,v⟩
  have ev' : fetchB.exec m = some u := by
    have hp' : m.heap = s.heap := rfl
    simp +decide [fetchB,Step.seqList,Step.exec,Store.put,pos,addr,hp',a,b,
      Finmap.mem_of_lookup_eq_some b,del,rows_erase_insert_of_notMem fi,u,z,y]
    rfl
  have go := Routine.seq_runs 27 (Step.sound _ 27 ev).1 (Step.sound _ 27 ev').1
  refine ⟨u,go.mono le_rfl (max_le le_rfl le_rfl),?_,ok.left,ok.right,pkt,rfl,sp,ok.sep,ok.sorted⟩
  constructor <;> rfl

end Fusion

end DCH.Unified.Merger.DisjointCoreTwoPhase
