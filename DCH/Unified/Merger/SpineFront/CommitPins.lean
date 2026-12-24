module
public import DCH.Unified.Merger.SpineFront.SelectedSplice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open Release Extract CutList
open FingerTree24Mut (Step)
def commitPins : Step 140 10 := .seq (.copy 106 2) (.seq (.copy 107 3) repoint)

variable {s : Machine} {x : Data} {lo pivot hi : Loc} {h f : Heap} {pkt : Word} {w e : ℕ}

theorem commit_exec (sp : Split s.heap h f)
    (cand : Candidates (bank s) x lo pivot hi pkt)
    (west : s.reg 106 = .ptr w) (east : s.reg 107 = .ptr e)
    (live : ∀ v ∈ [lo,hi], ∀ i ∈ guardTarget pivot v, i ∈ h) :
    ∃ t, (commitPins.toRoutine 0).Runs s t 26 s.size ∧
      Split t.heap (retarget h lo pivot hi w e) f ∧ t.size = s.size ∧
      ∀ i : Fin 140, i = 1 ∨ 4 < i.val → t.reg i = s.reg i := by
  let y := (s.put 2 (.ptr w)).put 3 (.ptr e)
  have same (i : Fin 140) (m : i = 1 ∨ 4 < i.val) : y.reg i = s.reg i := by
    simp [y,Store.put,show i ≠ 2 by omega,show i ≠ 3 by omega]
  have arg : bank y = bank s := funext fun j => same (Fin.natAdd 124 j) (.inr (by simp;omega))
  obtain ⟨t,ev,out,keep⟩ :=
    repoint_exec (s:=y) (w:=w) (e:=e) (lo:=lo) (hi:=hi) sp (arg.symm ▸ cand) rfl rfl (live _ (by simp)) (live _ (by simp))
  have eq : commitPins.exec s = some t := by
    simp +decide [commitPins,Step.exec,Store.put,west,east]
    exact ev
  refine ⟨_,(Step.sound _ 0 eq).1.mono (by decide) le_rfl,out,?_,fun i m =>
    (keep i (by omega)).trans (same _ m)⟩
  rw [Store.size,Store.size,out.size,sp.size,retarget_keys]

theorem commit_full {s : Full} {owned : Heap} {vs : List Loc}
    (sp : Split s.heap owned (h ∪ f)) (sep : h.Disjoint f)
    (cand : Candidates (bank (core s)) x lo pivot hi pkt)
    (west : (core s).reg 106 = .ptr (westGuard lo hi vs).cache)
    (east : (core s).reg 107 = .ptr (eastGuard lo hi vs).cache)
    (live : ∀ v ∈ [lo,hi], ∀ i ∈ guardTarget pivot v, i ∈ h) :
    ∃ t, ((commitPins.toRoutine 0).bank R_win).Runs s t 26 s.size ∧
      Split t.heap owned (repaired h lo pivot hi vs ∪ f) ∧
      (repaired h lo pivot hi vs).Disjoint f ∧ t.size = s.size ∧
      ∀ i : Fin 140, i = 1 ∨ 4 < i.val → (core t).reg i = (core s).reg i := by
  obtain ⟨part,dis⟩ := sp.swap sep
  obtain ⟨z,go,out,sz,keep⟩ := commit_exec part cand west east live
  let extra := s.extra (R:=140) (K:=R_win)
  have call := (commitPins.toRoutine 0).bank_runs extra go
  rw [show (core s).extend extra = s from Store.extend_base _] at call
  refine ⟨_,call,(out.swap dis).1,(out.swap dis).2,sz,?_⟩
  rw [show core (z.extend extra) = z from Store.base_extend ..]
  exact keep

end DCH.Unified.Merger.SpineFront
