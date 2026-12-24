module

public import DCH.Unified.Merger.SmallSideMerger.Fingers
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SmallSideMerger
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine
open FingerTree24Mut (Step)
open scoped Classical


variable {s : Mem} {c : Cell} {xs ys : List Cell}

theorem seek_runs (src : Copy.Source s.heap (.report 1) xs)
    (reads : ∀ x ∈ xs, Readable s.heap x)
    (cur : s.reg 10 = head xs) (col : s.reg 12 = .scalar c.point.1)
    (base : s.reg 13 = .ptr c.base) (nil : s.reg 8 = .nil)
    (rgt : s.reg 6 = .nil) (empty : s.reg 7 = .nil) :
    ∃ t, seek.Runs s t (22*xs.length+1) s.size ∧ t.heap = s.heap ∧
      Found t (near c (s.reg 5) xs) ∧ Saved s t := by
  induction xs generalizing s with
  | nil => exact ⟨s,whileNeq_done (cur.trans nil.symm),rfl,⟨rfl,rgt,empty⟩,fun _ _ => rfl⟩
  | cons x xs ih =>
    obtain ⟨⟨r,lk,b,n⟩,_,tail⟩ := src
    obtain ⟨v,rd,a⟩ := reads _ List.mem_cons_self
    change r 1 = head xs at n
    change s.reg 10 = .ptr x.addr at cur
    have diff : s.reg 10 ≠ s.reg 8 := by simp [cur,nil]
    rw [near,List.length_cons]
    split
    next lt =>
      let u := (((s.put 14 (.ptr x.base)).put 15 (.scalar x.point.1)).put
        5 (.ptr x.addr)).put 10 (head xs)
      have ev : seekStep.exec s = some u := by
        simp +decide [seekStep,Step.seqList,Step.exec,Store.put,u,cur,lk,b,rd,a,col,lt,n]
      have run : (seekStep.toRoutine 8).Runs s u 20 s.size :=
        (Step.sound _ _ ev).1.mono (by decide) le_rfl
      obtain ⟨t,go,eq,found,save⟩ := ih (s:=u) tail (fun _ m => reads _ (.tail _ m))
        (by simp [u,Store.put]) (by simp +decide [u,Store.put,col])
        (by simp +decide [u,Store.put,base]) (by simp +decide [u,Store.put,nil])
        (by simp +decide [u,Store.put,rgt]) (by simp +decide [u,Store.put,empty])
      rw [show u.reg 5 = .ptr x.addr by simp +decide [u,Store.put]] at found
      refine ⟨t,(whileNeq_step diff run go).mono (by omega)
        (by have := run.output_size;omega),eq,found,?_⟩
      intro i hi
      rw [save i hi]
      simp [u,Store.put,show i ≠ 5 by omega,show i ≠ 10 by omega,
        show i ≠ 14 by omega,show i ≠ 15 by omega]
    next ge =>
      obtain ⟨t,run,eq,done,found,save⟩ := seek_stop cur lk b rd a col base nil empty ge
      have halt : seek.Runs t t 1 t.size := whileNeq_done done
      exact ⟨t,(whileNeq_step diff run halt).mono (by omega)
        (by have := run.output_size;omega),eq,found,save⟩

def prepare : Step 16 10 := .seqList [.clear 5,.clear 6,.clear 7,.clear 8,
  .ifEq 1 8 (.clear 10) (.seqList [.read 1 0 13,.read 13 0 12,.copy 0 10])]

def search : CertRefine.Program := .seq 8 (prepare.toRoutine 8) seek

theorem search_runs (a : Copy.Source s.heap (.report 1) xs)
    (b : Copy.Source s.heap (.report 1) ys)
    (read : ∀ x ∈ xs ++ ys, Readable s.heap x)
    (partner : s.reg 0 = head xs) (short : s.reg 1 = head ys) :
    ∃ t, search.Runs s t (22*xs.length+20) s.size ∧ t.heap = s.heap ∧
      Found t (fingers ys xs) ∧ ∀ i : Fin 16, i.val ≤ 4 ∨ i = 9 ∨ i = 11 → t.reg i = s.reg i := by
  let u := (((s.put 5 .nil).put 6 .nil).put 7 .nil).put 8 .nil
  cases ys with
  | nil =>
    let t := u.put 10 .nil
    change s.reg 1 = .nil at short
    have ev : prepare.exec s = some t := by
      simp +decide [prepare,Step.seqList,Step.exec,Store.put,short,t,u]
    have run : (prepare.toRoutine 8).Runs s t 14 s.size := (Step.sound _ _ ev).1
    have halt : seek.Runs t t 1 t.size := whileNeq_done (by simp +decide [t,u,Store.put])
    refine ⟨t,(Routine.seq_runs 8 run halt).mono (by omega) (max_le le_rfl run.output_size),
      rfl,by simp +decide [Found,t,u,Store.put,fingers],?_⟩
    intro i hi
    simp [t,u,Store.put,show i ≠ 10 by omega,show i ≠ 5 by omega,show i ≠ 6 by omega,
      show i ≠ 7 by omega,show i ≠ 8 by omega]
  | cons c cs =>
    obtain ⟨⟨r,lk,z,_⟩,_⟩ := b
    obtain ⟨v,l,x⟩ := read c (List.mem_append_right _ List.mem_cons_self)
    let w := ((u.put 13 (.ptr c.base)).put 12 (.scalar c.point.1)).put 10 (head xs)
    change s.reg 1 = .ptr c.addr at short
    have ev : prepare.exec s = some w := by
      simp +decide [prepare,Step.seqList,Step.exec,Store.put,w,u,short,lk,z,l,x,partner]
    have run : (prepare.toRoutine 8).Runs s w 14 s.size := (Step.sound _ _ ev).1
    obtain ⟨t,go,eq,found,save⟩ := seek_runs (c:=c) (s:=w) a
      (fun _ m => read _ (List.mem_append_left _ m))
      (by simp [w,Store.put]) (by simp +decide [w,Store.put]) (by simp +decide [w,Store.put])
      (by simp +decide [w,u,Store.put]) (by simp +decide [w,u,Store.put])
      (by simp +decide [w,u,Store.put])
    rw [show w.reg 5 = .nil by simp +decide [w,u,Store.put]] at found
    refine ⟨t,(Routine.seq_runs 8 run go).mono (by omega) (max_le le_rfl run.output_size),
      eq,found,?_⟩
    intro i hi
    rw [save i (by omega)]
    simp [w,u,Store.put,show i ≠ 10 by omega,show i ≠ 5 by omega,show i ≠ 6 by omega,
      show i ≠ 7 by omega,show i ≠ 8 by omega,show i ≠ 12 by omega,show i ≠ 13 by omega]

end DCH.Unified.Merger.SmallSideMerger
