module
public import DCH.Unified.Merger.DisjointCoreWindow.StationaryData
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.SearchBounds
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open DisjointCoreTwoPhase
open FingerTree24Mut (Step)
open Handoff (apart)

def phaseView (s : Store R_win 10) : DisjointCoreTwoPhase.State :=
  ⟨fun i => if h : i.val < R_win then s.reg ⟨i.val,h⟩ else .nil,s.heap⟩

theorem read (s : Store R_win 10) (i : Fin 35) :
    saved (phaseView s) (DisjointCoreTwoPhase.cell i) = s.reg (Handoff.cell i) := by
  change (if h : CertRefine.Color.R + i.val < R_win then
    s.reg ⟨CertRefine.Color.R + i.val,h⟩ else .nil) = _
  exact dite_eq_left (Handoff.cell i).isLt

def setup : Step R_win 10 := .seqList [
  .clear (Handoff.cell 14),.clear (Handoff.cell 15),.clear (Handoff.cell 16),.clear (Handoff.cell 17)]

structure Ready (s t : Store R_win 10) : Prop where
  heap : t.heap = s.heap
  low : ∀ i : Fin 124, i.val < 32 → t.reg (win i) = s.reg (win i)
  keep : ∀ i : Fin 35, i.val < 14 ∨ 17 < i.val → t.reg (Handoff.cell i) = s.reg (Handoff.cell i)
  bounds : ∀ i : Fin 10, 4 ≤ i.val → i.val ≤ 7 → saved (phaseView t) (Emit.source i) = .nil

theorem setup_runs (s : Store R_win 10) :
    ∃ t, (setup.toRoutine (win 8)).Runs s t 7 s.size ∧ Ready s t := by
  let t := (((s.put (Handoff.cell 14) .nil).put (Handoff.cell 15) .nil).put (Handoff.cell 16) .nil).put (Handoff.cell 17) .nil
  have go : setup.exec s = some t := rfl
  refine ⟨t,(Step.sound _ _ go).1,rfl,?_,?_,?_⟩
  · intro i h
    simp [t,Store.put,apart h]
  · intro i h
    have ne (j : Fin 35) (a : 14 ≤ j.val) (b : j.val ≤ 17) : Handoff.cell i ≠ Handoff.cell j :=
      mt Handoff.cells.mp (by omega)
    simp [t,Store.put,ne 14 (by decide) (by decide),ne 15 (by decide) (by decide),
      ne 16 (by decide) (by decide),ne 17 (by decide) (by decide)]
  intro i l h
  rw [Emit.source,read]
  have cases : i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> simp +decide [t,Store.put,Handoff.cells]

variable {s t : Store R_win 10} {d : WindowData} {br : SearchBracket d}

theorem Ready.registers (a : Ready s t) (full : Full br)
    (west : s.reg (Handoff.cell 18) = .ptr br.fence.l) (east : s.reg (Handoff.cell 19) = .ptr br.fence.r) :
    br.Registers (phaseView t) := by
  refine ⟨(a.bounds 4 (by decide) (by decide)).trans full.ll.symm,
    (a.bounds 5 (by decide) (by decide)).trans full.lh.symm,
    (a.bounds 6 (by decide) (by decide)).trans full.rl.symm,
    (a.bounds 7 (by decide) (by decide)).trans full.rh.symm,?_,?_⟩
  · rw [Emit.source,read];exact (a.keep 18 (by decide)).trans west
  rw [Emit.source,read];exact (a.keep 19 (by decide)).trans east

end DCH.Unified.Merger.DisjointCoreWindow.SearchBounds
