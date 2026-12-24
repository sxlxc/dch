module

public import DCH.Unified.Merger.DirectLinks.Candidates
public import DCH.Unified.Merger.DirectLinks.Output
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Repair

def changeField (h : Rows 10) (w : Word) (f : Fin 10) (v : Word) :=
  match w with
  | .ptr i => h.insert i (Function.update (fieldAt h i) f v)
  | _ => h

def rightEdge : Step regs 10 := .ifEq 27 8 .skip (.write 27 8 26)
def leftEdge : Step regs 10 := .ifEq 26 8 (.write 18 2 27) (.write 26 9 27)
def detach : Code := ifEq 20 8
  (.seq 8 (leftEdge.toRoutine 8) (rightEdge.toRoutine 8)) (Routine.skip regs 10)

def detached (s : State) (h : Rows 10) (shared : Prop) :=
  if shared then h else
    let g := if s.reg 26 = .nil then changeField h (s.reg 18) 2 (s.reg 27)
      else changeField h (s.reg 26) 9 (s.reg 27)
    changeField g (s.reg 27) 8 (s.reg 26)

variable {d : Directory} {I : Inputs} {loc : LocatorTable} {side : Bool}
    {p : Point} {L : List Point} {s t : State} {h f live : Rows 10}
    {cs : List Cell} {ls bs rs : List ℕ} {A : Finset ℕ}

theorem right_runs (sub : A ⊆ t.heap.keys) (next : Target A (t.reg 27))
    (nil : t.reg 8 = .nil) :
    ∃ u, (rightEdge.toRoutine 8).Runs t u 2 t.size ∧ u.reg = t.reg ∧
      u.heap = changeField t.heap (t.reg 27) 8 (t.reg 26) ∧ Preserves t.heap u.heap A := by
  rcases next with e|⟨i,m,e⟩
  · exact ⟨t,(Step.sound _ _ (by simp [rightEdge,Step.exec,e,nil])).1,rfl,
      by rw [e];rfl,.refl ..⟩
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (sub m))
  let u : State := ⟨t.reg,t.heap.insert i (Function.update r 8 (t.reg 26))⟩
  have ev : rightEdge.exec t = some u := by simp [rightEdge,Step.exec,e,nil,lk,u]
  exact ⟨u,(Step.sound _ _ ev).1,rfl,by simp [changeField,e,u,show fieldAt t.heap i = r from
    funext (at_read lk)],overwrite m lk (fun _ _ => Function.update_of_ne (by omega) ..)⟩

theorem left_runs (sub : A ⊆ t.heap.keys) (prev : Target A (t.reg 26))
    (root : ∃ i ∈ A, t.reg 18 = .ptr i) (nil : t.reg 8 = .nil) :
    ∃ u, (leftEdge.toRoutine 8).Runs t u 2 t.size ∧ u.reg = t.reg ∧
      u.heap = (if t.reg 26 = .nil then changeField t.heap (t.reg 18) 2 (t.reg 27)
        else changeField t.heap (t.reg 26) 9 (t.reg 27)) ∧ Preserves t.heap u.heap A := by
  rcases prev with e|⟨i,m,e⟩
  · obtain ⟨i,m,ptr⟩ := root
    obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (sub m))
    let u : State := ⟨t.reg,t.heap.insert i (Function.update r 2 (t.reg 27))⟩
    have ev : leftEdge.exec t = some u := by simp [leftEdge,Step.exec,e,nil,lk,u,ptr]
    exact ⟨u,(Step.sound _ _ ev).1,rfl,by simp [changeField,e,u,ptr,show fieldAt t.heap i = r from
      funext (at_read lk)],overwrite m lk (fun _ _ => Function.update_of_ne (by omega) ..)⟩
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (sub m))
  let u : State := ⟨t.reg,t.heap.insert i (Function.update r 9 (t.reg 27))⟩
  have ev : leftEdge.exec t = some u := by simp [leftEdge,Step.exec,e,nil,lk,u]
  exact ⟨u,(Step.sound _ _ ev).1,rfl,by simp [changeField,e,u,show fieldAt t.heap i = r from
    funext (at_read lk)],overwrite m lk (fun _ _ => Function.update_of_ne (by omega) ..)⟩

theorem detach_runs (a : Facts d I loc side p L h f s live cs ls bs rs)
    (k : Preserves s.heap t.heap live.keys)
    (hi : ∀ i : Fin regs, 16 ≤ i.val → i.val ≤ 32 → t.reg i = s.reg i)
    (nil : t.reg 8 = .nil) (flag : t.reg 20 = .nil ↔ p ∉ I.side (!side)) :
    ∃ u, detach.Runs t u 6 t.size ∧ u.reg = t.reg ∧
      u.heap = detached s t.heap (p ∈ I.side (!side)) ∧ Preserves s.heap u.heap live.keys := by
  by_cases m : p ∈ I.side (!side)
  · have ne : t.reg 20 ≠ t.reg 8 := by rw [nil];exact fun e => flag.mp e m
    have run := ifEq_false (P:=Routine.seq 8 (leftEdge.toRoutine 8) (rightEdge.toRoutine 8))
      ne (Routine.skip_runs t)
    exact ⟨t,run.mono (by omega) (by omega),rfl,by simp [detached,m],k⟩
  have dom : live.keys ⊆ t.heap.keys := by
    rw [k.keys]
    intro i m
    obtain ⟨_,l⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
    exact Finmap.mem_of_lookup_eq_some (a.heap _ _ l)
  have l := hi 26 (by decide) (by decide)
  have r := hi 27 (by decide) (by decide)
  have top := hi 18 (by decide) (by decide)
  obtain ⟨u,x,save,hu,px⟩ := left_runs dom (by rw [l];exact a.hull.1)
    (by rw [top];exact a.core m) nil
  obtain ⟨v,y,out,hv,py⟩ := right_runs (t:=u) (px.keys.symm ▸ dom)
    (by rw [save,r];exact a.hull.2) (by rw [save,nil])
  have run := ifEq_true (Q:=Routine.skip regs 10) ((flag.mpr m).trans nil.symm)
    (Routine.seq_runs 8 x y)
  have sz := x.output_size
  exact ⟨v,run.mono (by omega) (by omega),out.trans save,
    by rw [hv,save,hu,l,r,top,detached,ite_eq_right m],(k.trans px).trans py⟩

end Repair

end DCH.Unified.Merger.DirectLinks
