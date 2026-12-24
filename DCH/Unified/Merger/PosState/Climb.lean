module

public import DCH.Unified.Merger.PosState.Resident
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Trees
open FingerTree24 (LevelsReclaimable LevelsAdjacent)

def climbStep : Step regs 10 := .seq (.copy 13 12) (.read 12 2 13)
def climb : Code := repeatWhileNeq 12 13 8 (climbStep.toRoutine 8)
def Kept (s t : State) := t.heap = s.heap ∧ ∀ j : Fin regs, j ≠ 12 → j ≠ 13 → t.reg j = s.reg j

variable {h : Rows 10} {a b root : ℕ} {s : State} {ds : List (List ℕ)} {as : List ℕ}

private theorem move (inc : Seed.Contains h s.heap) (cur : s.reg 13 = .ptr a)
    (p : Parent h a b) :
    ∃ t, (climbStep.toRoutine 8).Runs s t 3 s.size ∧ Kept s t ∧
      t.reg 12 = .ptr a ∧ t.reg 13 = .ptr b := by
  obtain ⟨r,l,e⟩ := p
  let t := (s.put 12 (.ptr a)).put 13 (.ptr b)
  have ev : climbStep.exec s = some t := by
    simp +decide [climbStep,Step.exec,cur,inc _ _ l,e,t,Store.put]
  exact ⟨t,(Step.sound _ _ ev).1,⟨rfl,fun j x y => by simp [t,Store.put,x,y]⟩,
    by simp +decide [t,Store.put]⟩

theorem climb_runs (lv : LevelsReclaimable root h ((a::as)::ds))
    (self : Parent h root root) (inc : Seed.Contains h s.heap) (cur : s.reg 13 = .ptr a)
    (before : s.reg 12 ≠ s.reg 13) :
    ∃ t, climb.Runs s t (5*((a::as)::ds).flatten.length+1) s.size ∧
      Kept s t ∧ t.reg 13 = .ptr root := by
  induction ds generalizing a as s with
  | nil =>
    obtain ⟨last,e,z,zs,rfl,rfl⟩ := lv.2.2.2
    simp at e
    obtain ⟨rfl,rfl⟩ := e
    obtain ⟨t,go,save,x,y⟩ := move inc cur self
    have done : climb.Runs t t 1 t.size := whileNeq_done (x.trans y.symm)
    exact ⟨t,(whileNeq_step before go done).mono
      (by simp) (by have := go.output_size;omega),save,y⟩
  | cons l ds ih =>
    have ne := (lv.2.1 l (by simp)).1
    obtain _|⟨b,bs⟩ := l
    · contradiction
    obtain ⟨r,lk,p,_⟩ := lv.2.2.1 _ _ ⟨[],ds,rfl⟩ a as b bs rfl rfl
    have nd := lv.1
    rw [List.flatten_cons,List.nodup_append] at nd
    have diff : a ≠ b := fun e => nd.2.2 a List.mem_cons_self b (by simp) e
    have tail : LevelsReclaimable root h ((b::bs)::ds) := by
      refine ⟨nd.2.1,fun _ m => lv.2.1 _ (.tail _ m),?_,?_⟩
      · rintro l k ⟨pre,suf,eq⟩
        exact lv.2.2.1 l k ⟨(a::as)::pre,suf,by rw [List.cons_append,← eq]⟩
      simpa using lv.2.2.2
    obtain ⟨u,go,keep,x,y⟩ := move inc cur (show Parent h a b from ⟨r,lk,p⟩)
    obtain ⟨t,run,out,z⟩ := ih tail (by rw [keep.1];exact inc) y (by simp [x,y,diff])
    exact ⟨t,(whileNeq_step before go run).mono
      (by simp only [List.flatten_cons,List.length_append,List.length_cons];omega)
      (by have := go.output_size;omega),⟨out.1.trans keep.1,fun j m n =>
        (out.2 j m n).trans (keep.2 j m n)⟩,z⟩

end Trees

end DCH.Unified.Merger.PosState
