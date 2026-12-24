module
public import DCH.Unified.Merger.DisjointCoreCreate.BridgeStep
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

namespace Bridge

structure Found (s t : Mem) (xs ys : List Loc)  : Prop extends Frame s t where
  path : Path t.heap ys
  nil : t.reg 13 = .nil
  right : t.reg 10 = first ys
  edge : Result xs (t.reg 14) ys

variable {xs ys : List Loc} {s : Mem}

theorem seek_runs (a : Start s xs) (ini : xs = [] → s.reg 10 = .nil) :
    ∃ t, ∃ (ys : List Loc), seek.Runs s t (13*(xs.length-ys.length)+1) s.size ∧ Found s t xs ys := by
  induction xs generalizing s with
  | nil =>
    have z : s.reg 9 = s.reg 13 := a.cur.trans a.nil.symm
    exact ⟨s,[],whileNeq_done z,⟨rfl,fun _ _ => rfl⟩,trivial,a.nil,ini rfl,by rw [a.prev];exact .done rfl⟩
  | cons p ps ih =>
    have ne : s.reg 9 ≠ s.reg 13 := by simp [a.cur,a.nil,first,front,optPtr]
    cases ps with
    | nil =>
      obtain ⟨t,go,h,z,nil,cur,l⟩ := last a
      have run : seek.Runs t t 1 t.size := whileNeq_done z
      refine ⟨t,[],(whileNeq_step ne go run).mono le_rfl (by simp [h.size]),
        h,trivial,nil,cur,?_⟩
      rw [l];exact .done rfl
    | cons q qs =>
      obtain ⟨u,go,h,step_⟩ := advance a
      split at step_
      next e =>
        obtain ⟨t,ys,tail,r⟩ := ih step_ (by simp)
        have bound := r.edge.bound
        exact ⟨_,ys,(whileNeq_step ne go tail).mono (by simp only [List.length_cons] at bound ⊢;omega)
          (by simp [h.size]),h.trans r.toFrame,r.path,r.nil,r.right,r.edge.skip e⟩
      next e =>
        obtain ⟨z,nil,cur,l⟩ := step_
        have run : seek.Runs u u 1 u.size := whileNeq_done z
        refine ⟨u,q::qs,(whileNeq_step ne go run).mono (by simp) (by simp [h.size]),
          h,by rw [h.heap];exact a.path.2,nil,cur,?_⟩
        rw [l];exact one e

def init (port : Fin 16) : Micro :=
  .seqList [.copy port 10,.copy 10 9,.clear 13,.clear 14]

def program (port : Fin 16) : TieBookWrapper.Code := .seq 8 ((init port).toRoutine 8) seek

theorem program_runs {port : Fin 16} (path : Path s.heap xs) (cur : s.reg port = first xs) :
    ∃ t, ∃ (ys : List Loc), (program port).Runs s t (13*(xs.length-ys.length)+9) s.size ∧ Found s t xs ys := by
  let v := (((s.put 10 (s.reg port)).put 9 (s.reg port)).put 13 .nil).put 14 .nil
  have go : ((init port).toRoutine 8).Runs s v 7 s.size := (Step.sound _ _ rfl).1
  have frame : Frame s v := by
    refine ⟨rfl,?_⟩
    intro i hi;fin_cases i <;> first | rfl | contradiction
  have ok : Start v xs := by
    refine ⟨path,?_,?_,?_⟩ <;> simp +decide [v,Store.put,cur]
  obtain ⟨t,ys,run,out⟩ := seek_runs ok (by rintro rfl;simp +decide [v,Store.put,cur,first,front,optPtr])
  exact ⟨_,_,(Routine.seq_runs 8 go run).mono (by omega) (max_le le_rfl le_rfl),
    frame.trans out.toFrame,out.path,out.nil,out.right,out.edge⟩

end Bridge

end DCH.Unified.Merger.DisjointCoreCreate
