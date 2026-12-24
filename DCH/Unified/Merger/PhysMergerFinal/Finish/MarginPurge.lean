module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginErase
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Margin
open FingerTree24Mut (Step)
open Indexing.Old (Journal entry)
open CutUndo (Reg Regs Scratch Edits)

def payload (book : Journal) : Regs := fun i =>
  if h : 8 ≤ i.val ∧ i.val < 56 then book ⟨i.val - 8,by omega⟩ else .nil

def purge : Routine 80 10 :=
  .seq 0 ((Step.const 1 1).toRoutine 0) (.seq 0 (steps false (List.finRange 8)) (steps true (List.finRange 8)))

def price := 520

def touched (book : Journal) : CutUndo.Predicate :=
  fun i j w => (∃ a, change book a i j w) ∨ ∃ a, affect true book a i j w

theorem payload_blank : payload (fun _ => .nil) = fun _ => .nil := by
  funext i
  simp [payload]

variable {book : Journal} {h k : Heap}

theorem purge_runs (pre : ∀ o a, valid o book h a) :
    ∃ n, purge.Runs ⟨payload book,h⟩ n price h.keys.card ∧ Edits h n.heap (touched book) := by
  let m : Scratch := ⟨payload book,h⟩
  let t := m.put 1 (.scalar 1)
  have first : (Step.const 1 1).exec m = some t := rfl
  have ready : holds book t.reg := by
    refine ⟨rfl,rfl,fun a => ?_⟩
    have ne : reg a ≠ 1 := by simp [reg,Fin.ext_iff];omega
    change Function.update (payload book) 1 (Word.scalar 1) (reg a) = _
    rw [Function.update_of_ne ne,payload,dite_eq_left (by simp [reg];omega)]
    exact congrArg book (Fin.ext (by simp [reg]))
  obtain ⟨n,go,keep,ed⟩ := steps_runs (ops:=List.finRange 8) ready (fun a _ => pre false a)
  have live : ∀ a, valid true book n.heap a := by
    intro a
    exact (pre true a).imp_right fun ⟨i,m,ptr⟩ => ⟨i,ed.keep m,ptr⟩
  obtain ⟨v,run,_,more⟩ := steps_runs (ops:=List.finRange 8) keep (fun a _ => live a)
  have initial := (Step.sound _ 0 first).1
  refine ⟨_,(Routine.seq_runs 0 initial (Routine.seq_runs 0 go run)).mono ?_
    (max_le le_rfl (max_le le_rfl go.output_size)),(ed.seq more).congr ?_⟩
  · simp [Step.cost,price]
  intro i j w
  simp [erase,touched]

theorem untouched_all (a : Edits h k (touched (fun _ => .nil))) : k = h := by
  apply Finmap.ext_lookup
  intro i
  exact a.away (by simp [touched,change,affect,triple])

theorem purge_none (h : Heap) :
    ∃ n, purge.Runs ⟨fun _ => .nil,h⟩ n price h.keys.card ∧ n.heap = h := by
  obtain ⟨n,go,ed⟩ := purge_runs (book:=fun _ => .nil) (h:=h) (fun _ _ => .inl rfl)
  rw [payload_blank] at go
  exact ⟨_,go,untouched_all ed⟩

end Margin

end DCH.Unified.Merger.PhysMergerFinal.Finish
