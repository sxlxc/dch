module
public import DCH.Unified.Merger.DisjointCoreCreate.CellLoop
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

open Cuts
namespace Cell

def move : Micro := .seq (.copy 0 1) (.read 0 1 0)
def tailLoop := repeatWhileNeq 0 3 8 (move.toRoutine 8)
def endOf : TieBookWrapper.Code := .seq 8 ((Step.seq (.clear 1) (.clear 3)).toRoutine 8) tailLoop

variable {s : Mem} {vs : List Loc} {u : State}

theorem tailLoop_runs (src : path s.heap vs) (cur : s.reg 0 = first vs) (nil : s.reg 3 = .nil) :
    ∃ t, tailLoop.Runs s t (5*vs.length+1) s.size ∧ t.heap = s.heap ∧
      t.reg 1 = if vs = [] then s.reg 1 else Payload.last vs := by
  induction vs generalizing s with
  | nil =>
    have eq : s.reg 0 = s.reg 3 := cur.trans nil.symm
    exact ⟨s,whileNeq_done eq,rfl,by simp⟩
  | cons v vs ih =>
    obtain ⟨⟨_,lk,n,_⟩,_,rest⟩ := src
    change s.reg 0 = .ptr v.addr at cur
    let w := (s.put 1 (.ptr v.addr)).put 0 (first vs)
    have ev : move.exec s = some w := by simp +decide [move,Step.exec,w,Store.put,cur,lk,n]
    have ne : s.reg 0 ≠ s.reg 3 := by simp [cur,nil]
    have go : (move.toRoutine 8).Runs s w 3 s.size := (Step.sound _ _ ev).1
    obtain ⟨t,more,hp,e⟩ := ih (s:=w) rest rfl nil
    refine ⟨t,(whileNeq_step ne go more).mono (by rw [List.length_cons];omega)
      (max_le (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)),hp,?_⟩
    rw [e,ite_eq_right (by simp : v::vs ≠ [])]
    cases vs with
    | nil => rw [ite_eq_left rfl];rfl
    | cons p ps =>
      rw [ite_eq_right (by simp : p::ps ≠ [])]
      simp [Payload.last]

theorem endOf_runs (src : path s.heap vs) (cur : s.reg 0 = first vs) :
    ∃ t, endOf.Runs s t (5*vs.length+5) s.size ∧ t.heap = s.heap ∧ t.reg 1 = Payload.last vs := by
  let w := (s.put 1 .nil).put 3 .nil
  have step : ((Step.seq (.clear 1) (.clear 3)).toRoutine 8).Runs s w 3 s.size :=
    (Step.sound _ _ rfl).1
  obtain ⟨t,run,hp,e⟩ := tailLoop_runs (s:=w) src cur rfl
  refine ⟨_,(Routine.seq_runs 8 step run).mono (by omega) (max_le le_rfl le_rfl),hp,?_⟩
  rw [e];split
  next eq => subst vs;rfl
  rfl

theorem small_run {p : TieBookWrapper.Code} {k : ℕ} {y : Mem}
    (go : p.Runs (localRegs u) y k u.size) :
    ∃ v, (p.bank 22).Runs u v k u.size ∧ localRegs v = y ∧
      ∀ i : Fin 22, v.reg (Fin.natAdd 16 i) = u.reg (Fin.natAdd 16 i) := by
  have run := p.bank_runs (u.extra (R:=16) (K:=22)) go
  rw [localRegs,Store.extend_base] at run
  exact ⟨_,run,Store.base_extend ..,fun i => by simp [Store.extend,Store.extra]⟩

end Cell
end DCH.Unified.Merger.DisjointCoreCreate
