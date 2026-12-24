module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.EventTurn
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open GuardWindowBridge Schedule DisjointCoreBack.LocalSearch
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (repeatWhileNeq whileNeq_step whileNeq_done)
namespace Emit
variable {s : Splitter.Mem} {e : Event} {xs ys : List Event}
variable {phy : Heap} {pool : Finset Point} {es : Entries}
local notation "SeqAt" => DisjointCoreBack.LocalSearch.Stream

theorem loop_runs (cur : s.reg 0 = headE xs) (zero : s.reg 10 = .nil)
    (acc : s.reg 3 = headE ys) (src : SeqAt s.heap phy pool es xs)
    (dst : SeqAt s.heap phy pool es ys) (nd : unique xs ys) :
    ∃ t, loop.Runs s t (16*xs.length+1) s.size ∧ t.reg 0 = .nil ∧
      t.reg 3 = headE (collect xs ys) ∧ SeqAt t.heap phy pool es (collect xs ys) ∧
      ((collect xs ys).map Event.slot).Nodup ∧
      t.size + xs.length + ys.length = s.size + (collect xs ys).length ∧
      ∀ i ∉ xs.map Event.slot, t.heap.lookup i = s.heap.lookup i := by
  induction xs generalizing s ys with
  | nil =>
    exact ⟨s,whileNeq_done (cur.trans zero.symm),cur,acc,dst,nd,rfl,fun _ _ => rfl⟩
  | cons e xs ih =>
    obtain ⟨u,one,ptr,hd,z,rest,out,uniq,sz,fr⟩ := turn_stream cur zero acc src dst nd
    obtain ⟨t,two,last,head,seq,unq,size,frame⟩ := ih ptr z hd rest out uniq
    have ne : s.reg 0 ≠ s.reg 10 := by rw [cur,zero];simp [headE,Arena.front]
    refine ⟨t,(whileNeq_step ne one two).mono (by simp;omega)
      (by have := one.output_size;omega),last,head,seq,unq,?_,?_⟩
    · rw [collect,List.length_cons];omega
    intro i h
    simp only [List.map_cons,List.mem_cons,not_or] at h
    exact (frame i h.2).trans (fr i h.1)

def init : Splitter.Micro := .seq (.clear 3) (.clear 10)
def drain : Splitter.Code := .seq 27 (init.toRoutine 27) (.seq 27 loop
  ((Step.copy 3 0).toRoutine 27))

theorem drain_runs (cur : s.reg 0 = headE xs) (src : SeqAt s.heap phy pool es xs)
    (nd : (xs.map Event.slot).Nodup) :
    ∃ t, drain.Runs s t (16*xs.length+7) s.size ∧ t.reg 0 = headE (collect xs []) ∧
      SeqAt t.heap phy pool es (collect xs []) ∧ ((collect xs []).map Event.slot).Nodup ∧
      t.size + xs.length = s.size + (collect xs []).length ∧
      ∀ i ∉ xs.map Event.slot, t.heap.lookup i = s.heap.lookup i := by
  let u := (s.put 3 .nil).put 10 .nil
  have one : (init.toRoutine 27).Runs s u 3 s.size := (Step.sound _ _ rfl).1
  obtain ⟨v,two,_,h,seq,uniq,sz,fr⟩ := loop_runs (s:=u) (ys:=[]) cur rfl rfl src
    (by trivial) (by simpa [unique] using nd)
  have three : ((Step.copy 3 0).toRoutine 27).Runs v (v.put 0 (v.reg 3)) 1 v.size :=
    (Step.sound _ _ rfl).1
  have bound : v.size ≤ s.size := two.output_size
  exact ⟨_,(Routine.seq_runs 27 one (Routine.seq_runs 27 two three)).mono
    (by omega) (by change max s.size (max s.size v.size) ≤ _;omega),h,seq,uniq,sz,fr⟩

end Emit

end DCH.Unified.Merger.DisjointCoreTwoPhase
