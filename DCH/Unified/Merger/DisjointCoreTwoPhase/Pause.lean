module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Archive
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Enqueue
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Step)

namespace Archive

/-- The suspended handle is in port 0. Slots 0 through 3 contain the
detached header, its closed flags, and the two archive neighbors. -/
def prepare : Step R_tp 10 := .seqList [
  .copy (port 0) (port 1),.copy (slot anchor) (port 0),.copy (slot (arg 1)) (port 2),
  .copy (slot (arg 2)) (port 3),.copy (slot (arg 3)) (port 4)]

def pause : Machine := .seq (port 27) (prepare.toRoutine (port 27)) routine

variable {z : SiteData} {s : State} {g f : Heap}

theorem Detached.lift (a : Detached f z) (sp : Split s.heap g f) : Detached s.heap z := by
  obtain ⟨⟨p,q,l,r,w,h⟩,⟨i,x⟩,⟨j,y⟩,u,v,d⟩ := a
  rw [sp.eq]
  exact ⟨⟨p,q,l,r,w,TieBookWrapper.rightRead sp.sep h⟩,⟨i,TieBookWrapper.rightRead sp.sep x⟩,
    ⟨j,TieBookWrapper.rightRead sp.sep y⟩,u,v,d⟩

theorem Detached.headers (a : Detached f z) : Headers f z := by
  obtain ⟨⟨p,q,l,r,w,h⟩,⟨i,x⟩,⟨j,y⟩,_⟩ := a
  exact ⟨p,q,l,r,w,i,j,h,x,y⟩

theorem prepare_runs (s : State) :
    ∃ u, (prepare.toRoutine (port 27)).Runs s u 9 s.size ∧
      u.heap = s.heap ∧ saved u = saved s ∧ (low u).reg 0 = saved s anchor ∧
      (low u).reg 1 = s.reg (port 0) ∧ (low u).reg 2 = saved s (arg 1) ∧
      (low u).reg 3 = saved s (arg 2) ∧ (low u).reg 4 = saved s (arg 3) := by
  let u := ((((s.put (port 1) (s.reg (port 0))).put (port 0) (saved s anchor)).put
    (port 2) (saved s (arg 1))).put (port 3) (saved s (arg 2))).put (port 4) (saved s (arg 3))
  have ev : prepare.exec s = some u := by
    simp [prepare,Step.seqList,Step.exec,u,Store.put,apart]
    rfl
  refine ⟨u,(Step.sound _ _ ev).1,rfl,?_,?_⟩
  · funext j
    change u.reg (slot j) = s.reg (slot j)
    simp [u,Store.put,apart]
  change u.reg (port 0) = _ ∧ u.reg (port 1) = _ ∧ u.reg (port 2) = _ ∧
    u.reg (port 3) = _ ∧ u.reg (port 4) = _
  simp +decide [u,Store.put]

theorem pause_runs (cur : saved s anchor = .ptr z.addr) (a : Detached s.heap z)
    (flag : saved s (arg 1) = {z with closed := true}.flags) (phi : ℕ) (g : Heap) :
    let y := suspend z (s.reg (port 0)) phi g
    ∃ t, pause.Runs s t 33 s.size ∧ saved t = saved s ∧
      t.heap = clean s.heap y (saved s (arg 2)) (saved s (arg 3)) ∧
      (low t).reg 0 = .ptr z.addr := by
  obtain ⟨u,one,h,k,ptr,root,bits,p,q⟩ := prepare_runs s
  obtain ⟨t,two,keep,heap,i⟩ := routine_runs (h.symm ▸ a) (ptr.trans cur) phi g (bits.trans flag)
  rw [h,root,p,q] at heap
  exact ⟨t,(Routine.seq_runs (port 27) one two).mono le_rfl (max_le le_rfl one.output_size),
    keep.trans k,heap,i⟩

end Archive

end DCH.Unified.Merger.DisjointCoreTwoPhase
