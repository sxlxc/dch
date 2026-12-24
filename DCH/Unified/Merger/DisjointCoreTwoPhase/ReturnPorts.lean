module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Retirement
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open FingerTree24Mut (Step)
open GuardWindowBridge Schedule PerturbCmp Filter DisjointCoreBack
namespace Cleanup

def ports : Step R_tp 10 := .seq (.clear (port 8)) (.copy (slot (cell 33)) (port 9))
def finish : Machine := .seq (port 27) reclaim (ports.toRoutine (port 27))
def cost (m raw : ℕ) := reclaimCost m raw + 4

theorem finish_runs {s : State} {frame phy : Heap} {m : ℕ} {xs : List Event}
    {pool : Finset Point} {es : Entries} {I J : Inputs} {K G : Finset Point}
    {q : Point} {side flip : Bool} {L : List Point}
    (edit : PerturbedEdit I K side q L J G flip)
    (pre : Pending s frame phy m pool es xs I J K G) :
    let ys := Emit.collect xs []
    ∃ t, finish.Runs s t (cost m xs.length) s.size ∧
      (low t).reg 0 = headE ys ∧ LocalSearch.Stream t.heap phy pool es ys ∧
      (ys.map Event.slot).Nodup ∧ t.size + xs.length + m = s.size + ys.length ∧
      (∀ i ∉ xs.map Event.slot, t.heap.lookup i = frame.lookup i) ∧
      (∀ᶠ τ in levels, ScheduleAt ys τ (painted τ I K) (painted τ J G)) ∧
      ys.length ≤ 2*L.length+12 ∧ (low t).reg 8 = .nil ∧ (low t).reg 9 = saved s (cell 33) := by
  intro ys
  obtain ⟨u,go,head,src,nd,sz,fr,sched,small,dir⟩ := reclaim_runs edit pre
  let t := (u.put (port 8) .nil).put (port 9) (saved u (cell 33))
  have ev : ports.exec u = some t := by
    simp only [ports,Step.exec,Store.put,Option.bind_some,Function.update_of_ne (apart (cell 33) 8)]
    rfl
  have last : (ports.toRoutine (port 27)).Runs u t 3 u.size := (Step.sound _ _ ev).1
  refine ⟨t,(Routine.seq_runs (port 27) go last).mono (by unfold cost;omega)
    (max_le le_rfl go.output_size),?_,src,nd,sz,fr,sched,small,?_,?_⟩
  · change t.reg (port 0) = _
    simpa +decide [t,Store.put] using (show u.reg (port 0) = headE ys from head)
  · change t.reg (port 8) = _
    simp +decide [t,Store.put]
  change t.reg (port 9) = _
  simp [t,Store.put,dir]

end Cleanup

end DCH.Unified.Merger.DisjointCoreTwoPhase
