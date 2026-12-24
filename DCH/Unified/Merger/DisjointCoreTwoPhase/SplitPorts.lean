module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.EventPorts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Step)
namespace Divide

def stage : Step R_tp 10 := .seqList [
  .read (slot anchor) 2 (port 10),.read (slot anchor) 3 (port 11),
  .read (slot anchor) 7 (port 12),.read (slot anchor) 8 (port 13),
  .copy (slot (arg 4)) (port 17),.copy (slot (arg 8)) (port 26)]

variable {s t : State} {z : SiteData} {p q l r : Word}

structure Staged (s t : State) (z : SiteData) (l r : Word) : Prop where
  heap : t.heap = s.heap.erase z.addr
  bank : saved t = saved s
  size : t.size + 1 = s.size
  lo : (low t).reg 10 = .ptr z.lo.addr
  hi : (low t).reg 11 = .ptr z.hi.addr
  first : (low t).reg 12 = l
  last : (low t).reg 13 = r
  flag : (low t).reg 17 = saved s (arg 4)
  work : (low t).reg 26 = saved s (arg 8)
  keep : ∀ i : Fin 32, i.val ≤ 9 ∨ i = 24 ∨ i = 25 → (low t).reg i = (low s).reg i

def transfer : Machine := .seq (port 27) (stage.toRoutine (port 27)) releaseHeader

theorem transfer_runs (pos : saved s anchor = .ptr z.addr)
    (head : s.heap.lookup z.addr = some (siteRow z p q l r)) :
    ∃ t, transfer.Runs s t 21 s.size ∧ Staged s t z l r := by
  let a := ((((s.put (port 10) (.ptr z.lo.addr)).put (port 11) (.ptr z.hi.addr)).put
    (port 12) l).put (port 13) r)
  let b := a.put (port 17) (saved s (arg 4))
  let u := b.put (port 26) (saved s (arg 8))
  have ev : stage.exec s = some u := by
    change s.reg (slot anchor) = _ at pos
    simp [stage,Step.seqList,Step.exec,Store.put,apart,pos,head,a,b,u]
    rfl
  have k : saved u = saved s := by
    funext j
    change u.reg (slot j) = s.reg (slot j)
    simp [u,b,a,Store.put,apart]
  obtain ⟨t,two,heap,size,reg⟩ := releaseHeader_runs (s:=u) (by rw [k,pos]) head
  have same : (low t).reg = (low u).reg :=
    congrArg (fun r => fun i => r (port i)) reg
  refine ⟨t,(Routine.seq_runs (port 27) (Step.sound _ _ ev).1 two).mono (by decide)
    (max_le le_rfl le_rfl),heap,(congrArg (fun r => fun i => r (slot i)) reg).trans k,size,
    ?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [same]
  all_goals try rfl
  intro i hi
  have ne (j : Fin 32) (h : 10 ≤ j.val ∧ j ≠ 24 ∧ j ≠ 25) : port i ≠ port j := by
    intro eq
    have v := congrArg Fin.val eq
    change i.val = j.val at v
    omega
  change u.reg (port i) = s.reg (port i)
  simp only [u,b,a,Store.put]
  repeat rw [Function.update_of_ne (ne _ (by decide))]

end Divide

end DCH.Unified.Merger.DisjointCoreTwoPhase
