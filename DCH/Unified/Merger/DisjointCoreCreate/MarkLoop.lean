module
public import DCH.Unified.Merger.DisjointCoreCreate.MarkStep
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

variable {s : Mem} {v : Loc} {vs : List Loc} {c : Cut} {cs : List Cut}
  {ws : Writes} {flag : Bool}

theorem At.live (a : At s flag vs (c::cs)) : s.reg 1 ≠ s.reg 3 := by
  rw [a.cut,a.nil];exact fun e => Word.noConfusion (show Word.ptr c.addr = .nil from e)

theorem loop_runs (tr : Trace flag vs cs ws) (a : At s flag vs cs) :
    ∃ t, loop.Runs s t (42*vs.length+1) s.size ∧ t.heap = applyWrites s.heap ws := by
  induction tr generalizing s with
  | done vs =>
    have eq : s.reg 1 = s.reg 3 := a.cut.trans a.nil.symm
    have go : loop.Runs s s 1 s.size := whileNeq_done eq
    exact ⟨_,go.mono (by omega) le_rfl,rfl⟩
  | skip ne _ ih =>
    obtain ⟨u,go,hp,b⟩ := outside a
    rw [decide_eq_false ne] at b
    obtain ⟨t,run,h⟩ := ih b
    have sz : u.size = s.size := by rw [Store.size,hp];rfl
    exact ⟨_,(whileNeq_step a.live go run).mono (by rw [List.length_cons];omega)
      (by omega),by rw [h,hp]⟩
  | enter eq _ ih =>
    obtain ⟨u,go,hp,b⟩ := outside a
    rw [decide_eq_true eq] at b
    obtain ⟨t,run,h⟩ := ih b
    have sz : u.size = s.size := by rw [Store.size,hp];rfl
    exact ⟨_,(whileNeq_step a.live go run).mono (by rw [List.length_cons];omega)
      (by omega),by rw [h,hp]⟩
  | mark ne _ ih =>
    obtain ⟨u,go,hp,b⟩ := inside a ne
    obtain ⟨t,run,h⟩ := ih b
    have sz := go.output_size
    exact ⟨_,(whileNeq_step a.live go run).mono (by rw [List.length_cons];omega)
      (by omega),by rw [h,hp];rfl⟩
  | leave eq _ ih =>
    obtain ⟨u,go,hp,b⟩ := exit a eq
    obtain ⟨t,run,h⟩ := ih b
    have sz := go.output_size
    exact ⟨_,(whileNeq_step a.live go run).mono (by rw [List.length_cons];omega)
      (by omega),by rw [h,hp]⟩

def init : Micro := .seq (.clear 2) (.clear 3)
def routine : TieBookWrapper.Code := .seq 8 (init.toRoutine 8) loop

theorem routine_runs (tr : Trace false vs cs ws)
    (tags : Tags s.heap vs cs) (src : path s.heap vs) (rows : track s.heap cs)
    (head : s.reg 0 = first vs) (cut : s.reg 1 = frontCut cs) :
    ∃ t, routine.Runs s t (42*vs.length+5) s.size ∧ t.heap = applyWrites s.heap ws := by
  let u := (s.put 2 .nil).put 3 .nil
  have go : (init.toRoutine 8).Runs s u 3 s.size := (Step.sound _ _ rfl).1
  obtain ⟨t,run,h⟩ := loop_runs (s:=u) tr ⟨tags,src,rows,head,cut,rfl,rfl⟩
  exact ⟨_,(Routine.seq_runs 8 go run).mono (by omega) (max_le le_rfl le_rfl),h⟩

end Mark
end DCH.Unified.Merger.DisjointCoreCreate
