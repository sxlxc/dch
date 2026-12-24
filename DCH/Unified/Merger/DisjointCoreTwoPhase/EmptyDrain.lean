module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.ReleaseBound
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TransferLimits
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

variable {side : Bool}

open FingerTree24Mut (Step)
open GuardWindowBridge Schedule DisjointCoreBack
open DCH.Unified.JoinDelete
namespace Cleanup

variable {s : State} {frame : Heap} {m : ℕ}

theorem finish_nil (pre : Retired s frame m) (nil : saved s (Emit.source 3) = .nil) :
    ∃ t, finish.Runs s t (cost m 0) s.size ∧ t.heap = frame ∧
      t.reg (port 0) = .nil ∧ t.reg (port 8) = .nil ∧ t.reg (port 9) = saved s (cell 33) := by
  obtain ⟨u,one,hp,cur,c,dir⟩ := setup_runs s
  obtain ⟨h,part,garbage,rfl⟩ := pre.rows
  obtain ⟨v,two,heap,_,keep,dk⟩ := routine_keep (s:=u) (hp.symm ▸ part)
    (by rw [cur];exact garbage)
  let r := v.put (port 0) (saved v (cell 34))
  have three := rCopy_runs v (slot (cell 34)) (port 0)
  have head : (low r).reg 0 = headE [] :=
    (show r.reg (port 0) = saved v (cell 34) by simp [r,Store.put]).trans (keep.trans (c.trans nil))
  obtain ⟨x,four,pos,_,_,_,fr⟩ := Emit.drain_runs (phy:=∅) (pool:=∅) (es:=[])
    head (by trivial) (by simp)
  obtain ⟨y,run,eq,bank⟩ := embed_runs four
  have yheap : y.heap = frame := by
    have same : x.heap = (low r).heap := Finmap.ext_lookup fun i => fr i (by simp)
    exact (congrArg Store.heap eq).trans (same.trans heap)
  have here : y.reg (port 0) = .nil := (congrArg (fun a => a.reg 0) eq).trans pos
  have directory : saved y (cell 33) = saved s (cell 33) := by
    rw [bank,← dir,← dk]
    exact Function.update_of_ne (apart (cell 33) 0) (saved v (cell 34)) v.reg
  let t := (y.put (port 8) .nil).put (port 9) (saved y (cell 33))
  have ev : ports.exec y = some t := by
    simp only [ports,Step.exec,Store.put,Option.bind_some,Function.update_of_ne (apart (cell 33) 8)]
    rfl
  have last : (ports.toRoutine (port 27)).Runs y t 3 y.size := (Step.sound _ _ ev).1
  have go := Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) two
    (Routine.seq_runs (port 27) three run))
  have us := one.output_size
  have vs := two.output_size
  have ys := run.output_size
  have rs : r.size = v.size := rfl
  have lowSize : (low r).size = r.size := rfl
  refine ⟨t,(Routine.seq_runs (port 27) go last).mono (by simp [cost,reclaimCost];omega)
    (by omega),yheap,?_⟩
  simp +decide [t,Store.put,here,directory]

end Cleanup

open Phase Fusion

theorem pack_idle {s : State} (cur : saved s (arg 3) = .nil) (zero : saved s (arg 9) = .nil)
    (empty : saved s (cell 25) = .nil) : packAllRoutine.Runs s s 3 s.size := by
  have eq : s.put (slot (cell 25)) .nil = s := by
    rw [← empty,reg_saved]
    simp [Store.put]
  have first : ((Step.clear (slot (cell 25)) : Step R_tp 10).toRoutine (port 27)).Runs
      s s 1 s.size := (Step.sound _ _ (show (Step.clear (slot (cell 25))).exec s = some s
        from congrArg some eq)).1
  have last : packLoop.Runs s s 1 s.size := whileNeq_done (cur.trans zero.symm)
  exact (Routine.seq_runs (port 27) first last).mono le_rfl (max_le le_rfl le_rfl)

theorem empty_drains (side : Bool) {s : State} {frame : Heap} {m : ℕ}
    (head : s.reg (port 0) = .nil) (zero : saved s (arg 9) = .nil)
    (cur : saved s (arg 3) = .nil) (empty : saved s (cell 25) = .nil) (nil : saved s (Emit.source 3) = .nil)
    (pre : Cleanup.Retired s frame m) :
    ∃ t, (twoPhaseCoreRoutine side).Runs s t (Cleanup.cost m 0 + 34) s.size ∧
      t.heap = frame ∧ t.reg (port 0) = .nil ∧ t.reg (port 8) = .nil ∧
      t.reg (port 9) = saved s (cell 33) := by
  have first : phaseOneRoutine.Runs s s 1 s.size := whileNeq_done (head.trans zero.symm)
  obtain ⟨v,init,hp,pos,list,_,key,keep⟩ := Fusion.init_runs s
  have halt : (Fusion.loop side).Runs v v 1 v.size := whileNeq_done ((pos.trans empty).trans key.symm)
  have join : (fuseAllRoutine side).Runs s v 9 s.size :=
    (Routine.seq_runs (port 27) init halt).mono le_rfl (max_le le_rfl init.output_size)
  let w := candidates side v
  have ptr : w.reg (port 0) = .nil := by
    simp only [w,candidates,Store.put,Function.update_of_ne (Fusion.separate _ _),
      Function.update_self,list]
  have stop : saved w (arg 9) = .nil := by
    simp (disch := first | exact apart _ _ | apply slots_ne; decide) only
      [w,reg_saved,candidates,Store.put,Function.update_of_ne]
    exact key
  have loop : drain.Runs w w 1 w.size := whileNeq_done (ptr.trans stop.symm)
  have second : (phaseTwoRoutine side).Runs v w 17 v.size :=
    (Routine.seq_runs (port 27) (loadCandidates_runs side v) loop).mono le_rfl (max_le le_rfl le_rfl)
  have fixed : Preserved s w := keep.trans (preserved_candidates side v)
  have garbage : Cleanup.Retired w frame m := by
    obtain ⟨h,part,dead,sz⟩ := pre.rows
    refine ⟨h,hp.symm ▸ part,?_,sz⟩
    rw [fixed _ (by unfold Protected;decide)]
    exact dead
  obtain ⟨t,last,out,h,z,d⟩ := Cleanup.finish_nil garbage
    ((fixed _ (by unfold Protected;decide)).trans nil)
  have middle := Routine.seq_runs (port 27) (pack_idle cur zero empty) join
  have go := Routine.seq_runs (port 27) first (Routine.seq_runs (port 27) middle
    (Routine.seq_runs (port 27) second last))
  exact ⟨t,go.mono (by omega) (by have := join.output_size;have := second.output_size;omega),
    out,h,z,d.trans (fixed _ (by unfold Protected;decide))⟩

end DCH.Unified.Merger.DisjointCoreTwoPhase
