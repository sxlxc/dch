module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FusionLoad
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

def Job.forward (j : Job) (side : Bool) (i : ℕ) (root : Word) (phi : ℕ) (h : Heap) : SiteData :=
  ⟨i,j.lo,j.hi,root,j.inner,j.keys,phi,h,none,side,true,false,false⟩

def publish (side : Bool) : Step R_tp 10 := .seqList [
  .alloc (port 0),.const (closedCode side) (port 2),.write (port 0) 1 (slot (cell 24)),
  .write (port 0) 2 (slot (cell 22)),.write (port 0) 3 (slot (cell 23)),
  .write (port 0) 4 (slot (arg 7)),.write (port 0) 6 (port 2),
  .copy (port 0) (slot (cell 24)),.copy (slot (arg 8)) (port 0)]

variable {s : State} {j : Job} {w : Word}

theorem publish_runs (side : Bool) (lo : saved s (cell 22) = .ptr j.lo.addr)
    (hi : saved s (cell 23) = .ptr j.hi.addr) (tail : saved s (arg 8) = w)
    (phi : ℕ) (h : Heap) :
    ∃ t i, let x := j.forward side i (saved s (arg 7)) phi h
      ((publish side).toRoutine (port 27)).Runs s t 17 (s.size+1) ∧
      t.heap = s.heap.insert i (siteRow x .nil (saved s (cell 24))) ∧ i ∉ s.heap ∧
      t.reg (port 0) = w ∧ t.reg (port 1) = s.reg (port 1) ∧
      saved t (cell 24) = .ptr i ∧ saved t (arg 9) = saved s (arg 9) ∧ Preserved s t := by
  let i := s.heap.keys.sup Nat.succ
  let x := j.forward side i (saved s (arg 7)) phi h
  let u := ((s.put (port 0) (.ptr i)).put (port 2) (.scalar (closedCode side))).put (slot (cell 24)) (.ptr i)
  let t : State := ⟨(u.put (port 0) w).reg,s.heap.insert i (siteRow x .nil (saved s (cell 24)))⟩
  rw [reg_saved] at lo hi tail
  have ev : (publish side).exec s = some t := by
    simp +decide [publish,Step.seqList,Step.exec,Store.put,t,u,i,lo,hi,tail,
      slots_ne (i:=arg 8) (j:=cell 24) (by decide)]
    congr 1
    funext k;fin_cases k <;> rfl
  refine ⟨t,i,(Step.sound _ _ ev).1,rfl,FingerTree24Mut.fresh_notMem_heap _,?_⟩
  have keep : Preserved s t := by
    intro k h
    have ne : slot k ≠ slot (cell 24) := slots_ne (by
      change k.val ≠ 24
      unfold Protected at h
      omega)
    simp only [reg_saved,t,u,Store.put,Function.update_of_ne ne,Function.update_of_ne (apart _ _)]
  simp only [keep,and_true]
  simp +decide [t,u,Store.put,reg_saved,slots_ne (i:=arg 9) (j:=cell 24) (by decide)]

end Fusion

end DCH.Unified.Merger.DisjointCoreTwoPhase
