module
public import DCH.Unified.Merger.DisjointCore.ReportStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Tape Split values bit Mem Micro Returned reverseTape reverse_runs)
open FingerTree24Mut (Step)

namespace Report
variable {d : Directory} {root k : ℕ} {I : Inputs} {H : Finset Point} {u : Point → ℕ}
  {v : TieBookWrapper.Data} {h a f : Heap} {ps acc : List Point} {s : Mem}

def loop : TieBookWrapper.Code := repeatWhileNeq 2 8 8 (push.toRoutine 8)

theorem loop_runs (part : Split s.heap a (h ∪ f)) (tape : Tape v a (s.reg 0) acc)
    (path : Path v h (s.reg 1) ps) (base : s.reg 2 = current v ps) (nil : s.reg 8 = .nil) :
    ∃ t g, loop.Runs s t (23*ps.length+1) (s.size+ps.length) ∧ Split t.heap g (h ∪ f) ∧
      Tape v g (t.reg 0) (ps.reverse ++ acc) ∧ t.reg 9 = s.reg 9 := by
  induction ps generalizing s a acc with
  | nil =>
    have eq : s.reg 2 = s.reg 8 := base.trans nil.symm
    exact ⟨s,a,whileNeq_done eq,part,by simpa using tape,rfl⟩
  | cons q qs ih =>
    obtain ⟨z,b,one,sz,left,tail,cur,nine,keep⟩ := push_runs part tape path base
    obtain ⟨t,g,go,out,done_,save⟩ := ih sz left tail cur (nine.trans nil)
    have ne : s.reg 2 ≠ s.reg 8 := by simp [base,nil,current]
    have size := one.output_size
    refine ⟨t,g,(whileNeq_step ne one go).mono ?_ ?_,out,?_,save.trans keep⟩
    · rw [List.length_cons];omega
    · rw [List.length_cons];omega
    simpa using done_

def init : Micro := .seqList [.clear 0,.clear 8,.read 9 8 1,.read 1 9 1,.read 1 9 1,
  .read 1 9 1,.read 1 0 2]

theorem init_runs (rep : DraftRep d root I H u k h) (heap : s.heap = h ∪ f)
    (cur : s.reg 9 = .ptr root) :
    ∃ t, (init.toRoutine 8).Runs s t 13 s.size ∧ t.heap = s.heap ∧ t.reg 9 = s.reg 9 ∧
      t.reg 0 = .nil ∧ t.reg 8 = .nil ∧ Path (values d I H u) h (t.reg 1) I.visible ∧
      t.reg 2 = current (values d I H u) I.visible := by
  obtain ⟨r,a,b,c,x,y,z,lk,e,la,ab,lb,bc,lc,path⟩ := start rep
  obtain ⟨j,q,eq,rd,bq⟩ := peek path
  let t := (((s.put 0 .nil).put 8 .nil).put 1 (z 9)).put 2 (q 0)
  have read {i row} (l : h.lookup i = some row) : s.heap.lookup i = some row := by
    rw [heap];exact leftRead l
  have ev : init.exec s = some t := by
    simp +decide [init,Step.seqList,Step.exec,Store.put,t,cur,read lk,e,read la,ab,
      read lb,bc,read lc,eq,read rd]
  refine ⟨t,(Step.sound _ _ ev).1,rfl,?_,?_,?_,?_,?_⟩ <;>
    simp +decide [t,Store.put,path,bq]

def publish : TieBookWrapper.Code :=
  .seq 8 (init.toRoutine 8) (.seq 8 loop (.seq 8 reverseTape (rCopy 1 0)))

theorem publish_runs (rep : DraftRep d root I H u k h) (heap : s.heap = h ∪ f)
    (sep : h.Disjoint f) (cur : s.reg 9 = .ptr root) :
    ∃ t, publish.Runs s t (32*I.visible.length+23) (s.size+I.visible.length) ∧
      t.reg 9 = .ptr root ∧ Returned (values d I H u) t.heap h f (t.reg 0) I.visible := by
  obtain ⟨z,go,hz,rz,zero,nil,path,base⟩ := init_runs rep heap cur
  have part : Split z.heap ∅ (h ∪ f) := ⟨by rw [hz,heap,Finmap.empty_union],TieBookWrapper.emptySep _⟩
  have empty : Tape (values d I H u) ∅ (z.reg 0) [] := ⟨[],by simp,by simp,zero,.nil⟩
  obtain ⟨y,a,run,split,tape,ry⟩ := loop_runs part empty path base nil
  rw [List.append_nil] at tape
  obtain ⟨w,b,rev,final,result,_,_,_,rw9⟩ := reverse_runs split tape
  rw [List.reverse_reverse] at result
  have sy := run.output_size
  have sw := rev.output_size
  have zs := go.output_size
  rw [List.length_reverse] at rev
  refine ⟨_,(Routine.seq_runs 8 go (Routine.seq_runs 8 run
    (Routine.seq_runs 8 rev (rCopy_runs w 1 0)))).mono (by omega) (by omega),?_,
    ⟨b,final.eq,final.sep,sep,?_⟩⟩
  · simp +decide [Store.put,rw9,ry,rz,cur]
  simpa [Store.put] using result

end Report

end DCH.Unified.Merger.DisjointCore
