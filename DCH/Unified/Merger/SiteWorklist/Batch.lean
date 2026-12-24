module

public import DCH.Unified.Merger.SiteWorklist.Attach
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Packet
open Fusion

def loop : Code := repeatWhileNeq 34 33 33 (step.toRoutine 33)

inductive Attached : List Site → List Span → List Site → Prop
  | nil : Attached [] [] []
  | cons {x xs b bs ys next} (tail : Attached xs bs ys) :
      Attached (x::xs) (b::bs) (fill x b next::ys)

variable {s : State} {base : Rows 10} {xs ys zs : List Site} {bs : List Span}

theorem Attached.metrics (a : Attached xs bs ys) :
    mass ys.reverse = mass xs ∧ reserve ys.reverse = reserve xs ∧
    (∀ y ∈ ys.reverse, y.cell.polarity = true) := by
  induction a with
  | nil => simp
  | cons _ ih =>
    simp only [List.reverse_cons,mass_append,reserve_append]
    simp only [mass,reserve,weight,List.map_reverse,List.sum_reverse,List.map_cons,
      List.sum_cons,List.map_nil,List.sum_nil,List.mem_reverse,List.forall_mem_cons,
      List.forall_mem_append,fill] at ih ⊢
    exact ⟨by omega,by omega,ih.2.2,by simp⟩

theorem loop_runs (a : Queue base s xs bs ys) (len : xs.length = bs.length) :
    ∃ t jobs, loop.Runs s t ((step.cost+2)*xs.length+1) s.size ∧
      Attached xs bs jobs ∧ WorklistRep base (t.reg 32) (jobs.reverse++ys) t.heap := by
  induction xs generalizing s bs ys with
  | nil =>
    have e : bs = [] := by simpa using len.symm
    subst bs
    obtain ⟨n,f,g,out,h,r⟩ := a
    generalize s.reg 35 = w at h
    cases h
    generalize ptr : s.reg 34 = p at r
    generalize heap : s.heap = u at r
    cases r
    exact ⟨s,[],(whileNeq_done (ptr.trans n.symm)).mono (by simp) le_rfl,.nil,heap.symm ▸ out⟩
  | cons x xs ih =>
    cases bs with
    | nil => simp at len
    | cons b bs =>
      have ne : s.reg 34 ≠ s.reg 33 := by
        obtain ⟨n,_,_,_,_,spans⟩ := a
        generalize s.reg 34 = w at spans ⊢
        generalize s.heap = u at spans
        cases spans
        simp [n]
      obtain ⟨u,go,post⟩ := step_runs a
      obtain ⟨t,jobs,run,batch,rep⟩ := ih post (by simpa using len)
      have := go.output_size
      exact ⟨t,_,(whileNeq_step ne go run).mono
        (by rw [List.length_cons,Nat.mul_add,Nat.mul_one];omega) (by omega),
        .cons (next:=s.reg 32) batch,by simpa using rep⟩

end Packet

end DCH.Unified.Merger.SiteWorklist
