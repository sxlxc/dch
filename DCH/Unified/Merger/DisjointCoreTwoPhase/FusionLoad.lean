module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FusionRead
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

theorem ports {i j} (d : i ≠ j) : port i ≠ port j :=
  fun eq => d (Fin.ext (congrArg (@Fin.val R_tp) eq))

theorem slots_ne {i j : Fin R_core} (d : i.val ≠ j.val) : slot i ≠ slot j :=
  fun eq => d (Nat.add_left_cancel (congrArg Fin.val eq))

theorem reg_low (s : State) (i) : (low s).reg i = s.reg (port i) := rfl
theorem reg_saved (s : State) (i) : saved s i = s.reg (slot i) := rfl
theorem separate (i j) : port i ≠ slot j := (apart j i).symm

def Protected (i : Fin R_core) := 10 ≤ i.val ∧ (i.val < 22 ∨ 24 < i.val)
def Preserved (s t : State) := ∀ i, Protected i → saved t i = saved s i

theorem Preserved.trans {s t u : State} (a : Preserved s t) (b : Preserved t u) :
    Preserved s u := fun i h => (b i h).trans (a i h)

structure Loaded (s u : State) (j : Job) (w : Word) : Prop where
  lo : saved u (arg 0) = .ptr j.revLo.addr
  hi : saved u (arg 1) = .ptr j.revHi.addr
  l : saved u (arg 2) = j.startL
  r : saved u (arg 3) = j.startR
  work : saved u (arg 4) = s.reg (port 1)
  first : saved u (arg 5) = j.first
  stop : saved u (arg 6) = j.stop
  tail : saved u (arg 8) = w
  low : saved u (cell 22) = .ptr j.lo.addr
  high : saved u (cell 23) = .ptr j.hi.addr
  acc : saved u (cell 24) = saved s (cell 24)
  nil : saved u (arg 9) = saved s (arg 9)
  keep : Preserved s u

def stage : Step R_tp 10 := .seqList [
  .copy (port 14) (slot (arg 0)),.copy (port 15) (slot (arg 1)),
  .copy (port 16) (slot (arg 2)),.copy (port 17) (slot (arg 3)),
  .copy (port 1) (slot (arg 4)),.copy (port 12) (slot (arg 5)),
  .copy (port 13) (slot (arg 6)),.copy (port 18) (slot (arg 8)),
  .copy (port 10) (slot (cell 22)),.copy (port 11) (slot (cell 23))]

variable {s u : State} {j : Job} {w : Word}

theorem stage_runs (h : Headers (low s) (low u) j w) (bank : saved u = saved s) :
    ∃ t, (stage.toRoutine (port 27)).Runs u t 19 u.size ∧ Loaded s t j w ∧ low t = low u := by
  let a := (((u.put (slot (arg 0)) (u.reg (port 14))).put (slot (arg 1)) (u.reg (port 15))).put
    (slot (arg 2)) (u.reg (port 16))).put (slot (arg 3)) (u.reg (port 17))
  let b := (((a.put (slot (arg 4)) (u.reg (port 1))).put (slot (arg 5)) (u.reg (port 12))).put
    (slot (arg 6)) (u.reg (port 13))).put (slot (arg 8)) (u.reg (port 18))
  let t := (b.put (slot (cell 22)) (u.reg (port 10))).put (slot (cell 23)) (u.reg (port 11))
  have ev : stage.exec u = some t := by
    simp [stage,Step.seqList,Step.exec,Store.put,separate,t,b,a]
  refine ⟨t,(Step.sound _ _ ev).1,?_,?_⟩
  · obtain ⟨prev,lo,hi,first,stop,left,right,l,r,tail⟩ := h
    constructor
    case keep =>
      intro i hi
      unfold Protected at hi
      simp (disch := apply slots_ne; simp only [arg,cell,Fin.val_castLE,Fin.val_castAdd]; omega)
        only [reg_saved,t,b,a,Store.put,Function.update_of_ne]
      exact congrFun bank i
    all_goals simp (disch := exact slots_ne (by decide)) only
      [reg_saved,t,b,a,Store.put,Function.update_self,Function.update_of_ne]; first | assumption | exact congrFun bank _
  have same : (low t).reg = (low u).reg := by
    funext i
    simp [reg_low,t,b,a,Store.put,separate]
  exact congrArg (fun r => (⟨r,u.heap⟩ : Splitter.Mem)) same

end Fusion

end DCH.Unified.Merger.DisjointCoreTwoPhase
