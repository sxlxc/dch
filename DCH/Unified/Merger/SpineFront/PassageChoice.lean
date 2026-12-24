module
public import DCH.Unified.Merger.SpineFront.PassageLoop
import Mathlib.Tactic

/-! Scan from the west sentinel to the east sentinel, preserving the ordinary pin and release registers. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open DisjointCoreCreate.Bridge Extract CutList

namespace Passage
open FingerTree24Mut (Step)
open TaggedLane Release


variable {s : Machine} {u v p lo hi : Loc} {vs pre xs : List Loc} {k f : Heap}
  {a b : Option Loc} {node loc : Row}

def choose := Routine.seq 104 (start.toRoutine 104) finish

theorem choose_runs (path : Tagged k xs (fun _ _ => none)) (assets : Assets k xs)
    (ptr : LocCaches k xs) (sp : Split s.heap k f) (cur : s.reg 105 = after xs)
    (lp : s.reg 126 = .ptr lo.addr) (rp : s.reg 127 = .ptr hi.addr)
    {l r : Row} (left : s.heap.lookup lo.addr = some l) (lc : l 2 = .ptr lo.cache)
    (right : s.heap.lookup hi.addr = some r) (rc : r 2 = .ptr hi.cache)
    (loTag : s.reg 131 = optPtr lo.shortcut) (hiTag : s.reg 133 = optPtr hi.shortcut)
    (center : s.reg 132 = optPtr p.shortcut) :
    ∃ t, choose.Runs s t (34*xs.length+47) s.size ∧ t.heap = s.heap ∧ Same s t ∧
      t.reg 111 = value (picked lo p hi xs false) ∧ t.reg 112 = value (picked lo p hi xs true) := by
  obtain ⟨y,begin_,hp,save,head,ok⟩ := start_runs lp left lc loTag center
  obtain ⟨t,run,heap,keep,last⟩ := finish_runs (s:=y) (pre:=[]) path assets ptr
    (by rw [hp];exact sp) rfl (head.trans cur) ok
    ((save 127 (by unfold saved;decide)).trans rp) (hp.symm ▸ right) rc
    ((save 133 (by unfold saved;decide)).trans hiTag)
  exact ⟨t,(Routine.seq_runs 104 begin_ run).mono (by omega)
    (max_le le_rfl begin_.output_size),heap.trans hp,fun i h => (keep i h).trans (save i h),last⟩

theorem Same.safe {s t : Machine} (keep : Same s t) :
    Preserved s t := fun i m => keep i (by unfold Release.safe at m;unfold saved;omega)


end Passage
end DCH.Unified.Merger.SpineFront
