module
public import DCH.Unified.Merger.DisjointCoreCreate.MarkCompare
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

namespace Mark

def finish : Micro := .ifEq 2 3 (.ifEq 6 3 (.copy 1 2) .skip)
  (.ifEq 6 3 (.seq (.read 1 2 1) (.clear 2)) (.write 4 7 1))
def step : TieBookWrapper.Code := .seq 8 comparePoint (finish.toRoutine 8)
def loop := repeatWhileNeq 1 3 8 step

variable {s : Mem} {v : Loc} {vs : List Loc} {c : Cut} {cs : List Cut}

theorem outside (a : At s false (v::vs) (c::cs)) :
    ∃ t, step.Runs s t 40 s.size ∧ t.heap = s.heap ∧
      At t (decide (v.point = c.left.point)) vs (c::cs) := by
  obtain ⟨u,go,hp,hd,ptr,act,nil,_,e⟩ := compare_runs a
  have z : u.reg 2 = .nil := act.trans a.state
  change u.reg 6 = if v.point = c.left.point then .nil else _ at e
  have tags : Tags u.heap vs (c::cs) := hp.symm ▸ a.tags.tail
  have src : path u.heap vs := hp.symm ▸ a.src.2
  have rows : track u.heap (c::cs) := hp.symm ▸ a.rows
  by_cases eq : v.point = c.left.point
  · have ev : finish.exec u = some (u.put 2 (.ptr c.addr)) := by
      simp +decide [finish,Step.exec,z,nil,e,eq,ptr]
    rw [decide_eq_true eq]
    exact ⟨_,(Routine.seq_runs 8 go (Step.sound _ _ ev).1).mono (by decide)
      (max_le le_rfl go.output_size),hp,tags,src,rows,hd,ptr,ptr.symm,nil⟩
  have ev : finish.exec u = some u := by simp +decide [finish,Step.exec,z,nil,e,eq]
  rw [decide_eq_false eq]
  exact ⟨_,(Routine.seq_runs 8 go (Step.sound _ _ ev).1).mono (by decide)
    (max_le le_rfl go.output_size),hp,tags,src,rows,hd,ptr,z,nil⟩

theorem exit (a : At s true (v::vs) (c::cs)) (eq : v.point = c.right.point) :
    ∃ t, step.Runs s t 40 s.size ∧ t.heap = s.heap ∧ At t false vs cs := by
  obtain ⟨u,go,hp,hd,ptr,act,nil,_,e⟩ := compare_runs a
  have z : u.reg 2 = .ptr c.addr := act.trans ((show s.reg 2 = s.reg 1 from a.state).trans a.cut)
  obtain ⟨q,rd,_,_,next_⟩ := a.rows.1
  have ev : finish.exec u = some ((u.put 1 (frontCut cs)).put 2 .nil) := by
    simp +decide [finish,Step.exec,z,nil,e,eq,probeEnd,ptr,hp,rd,next_]
  exact ⟨_,(Routine.seq_runs 8 go (Step.sound _ _ ev).1).mono (by decide)
    (max_le le_rfl go.output_size),hp,show Tags u.heap vs cs from hp.symm ▸ a.tags.tail.drop,
    show path u.heap vs from hp.symm ▸ a.src.2,show track u.heap cs from hp.symm ▸ a.rows.2,
    hd,rfl,rfl,nil⟩

theorem inside (a : At s true (v::vs) (c::cs)) (ne : v.point ≠ c.right.point) :
    ∃ t, step.Runs s t 40 s.size ∧ t.heap = stamp s.heap v c ∧ At t true vs (c::cs) := by
  obtain ⟨u,go,hp,hd,ptr,act,nil,loc,e⟩ := compare_runs a
  have z : u.reg 2 = .ptr c.addr := act.trans ((show s.reg 2 = s.reg 1 from a.state).trans a.cut)
  obtain ⟨_,lk,_⟩ := a.src.1
  let t : Mem := ⟨u.reg,stamp s.heap v c⟩
  have ev : finish.exec u = some t := by
    simp +decide [finish,Step.exec,z,nil,e,ne,probeEnd,ptr,hp,loc,t,stamp,updField,lk]
  exact ⟨_,(Routine.seq_runs 8 go (Step.sound _ _ ev).1).mono (by decide)
    (max_le le_rfl go.output_size),rfl,a.tags.tail.move (fun h => edit h),path_edit a.src.2,
    track_edit a.rows,hd,ptr,z.trans ptr.symm,nil⟩

end Mark
end DCH.Unified.Merger.DisjointCoreCreate
