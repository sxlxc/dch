module

public import DCH.Unified.Merger.DirectLinks.Induction
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Merge
variable {xs ys : List Site} {h f : Rows 10} {s : State}

theorem loop_runs (r : Ready h xs ys) (heap : s.heap = h ∪ f)
    (left : s.reg 10 = front xs) (right : s.reg 11 = front ys) (nil : s.reg 8 = .nil) :
    ∃ t g, loop.Runs s t (32*(xs.length+ys.length)+1) s.size ∧ t.heap = g ∪ f ∧
      Effect h g xs ys ∧ Stay s t := by
  generalize size : xs.length + ys.length = n
  induction n using Nat.strong_induction_on generalizing xs ys s h with
  | h n ih =>
    cases xs with
    | nil =>
      refine ⟨s,h,(whileNeq_done (body:=step.toRoutine 8) (g:=8) (left.trans nil.symm)).mono
        (by omega) le_rfl,heap,⟨rfl,fun _ _ => rfl,fun _ _ _ => rfl,by simp,?_⟩,fun _ _ => rfl⟩
      exact fun a m => .inl ⟨r.right.nil m,by simp⟩
    | cons a xs =>
      have ne : s.reg 10 ≠ s.reg 8 := by simp [left,nil,front]
      cases ys with
      | nil =>
        let u := s.put 10 .nil
        have ev : step.exec s = some u := by simp [step,Step.exec,right,nil,front,u]
        have go : (step.toRoutine 8).Runs s u 30 s.size :=
          (Step.sound _ _ ev).1.mono (by decide) le_rfl
        have done : loop.Runs u u 1 u.size := whileNeq_done (by simp +decide [u,Store.put,nil])
        refine ⟨u,h,(whileNeq_step ne go done).mono (by simp at size;omega)
          (by have := go.output_size;omega),heap,⟨rfl,fun _ _ => rfl,fun _ _ _ => rfl,
            fun _ m => .inl ⟨r.left.nil m,by simp⟩,by simp⟩,?_⟩
        intro i hi
        exact Function.update_of_ne (by unfold regs at *;omega : i ≠ 10) ..
      | cons b ys =>
        obtain ⟨u,g,us,vs,go,hu,z,p,q,save⟩ := advance heap r.left r.right r.split.2.2.1 left right nil
        obtain ⟨ready,lt⟩ := z.next r
        obtain ⟨t,k,run,ht,e,keep⟩ :=
          ih _ (lt.trans_eq size) ready hu p q ((save 8 (by decide)).trans nil) rfl
        have sz := go.output_size
        exact ⟨t,k,(whileNeq_step ne go run).mono (by omega) (by omega),ht,
          z.finish r e,fun i hi => (keep i hi).trans (save i hi)⟩

end Merge

end DCH.Unified.Merger.DirectLinks
