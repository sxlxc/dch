module

public import DCH.Merger.Machine.ReplaceCommitFrame
public import DCH.Merger.SearchSpineDeltaOld
import Mathlib.Tactic

/-! Build the incident and birth queues in the event rows. Writes on the new stream leave all four source shell pointers and the columns intact. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open scoped Classical

open Cslib.Algorithms.Lean
namespace Difference
variable {i j : ℕ} {f : Fin 9} {h k : Storage} {xs ys zs : List ℕ} {s t : Mem}

def wire (h : Storage) (f : Fin 9) : List ℕ → TimeM ℕ Storage
  | [] => do TimeM.tick 1; return h
  | x::tail => do
    TimeM.tick 5
    let k ← wire h f tail
    return setField k x f (nextAt tail .nil)

structure Wired (h k : Storage) (f : Fin 9) (xs : List ℕ) : Prop where
  keys : k.keys=h.keys
  path : SourceSplice.Links k f xs .nil
  frame : ∀i j,i∉xs ∨ j≠f → read k i j=read h i j
  refs : RefsKept h k

theorem wired (h : Storage) (f : Fin 9) (xs : List ℕ)
    (live : ∀i∈xs,i∈h.keys) (once : xs.Nodup) :
    Wired h (wire h f xs).ret f xs ∧ (wire h f xs).time=5*xs.length+1 := by
  induction xs with
  | nil => exact ⟨⟨rfl,trivial,fun _ _ _ => rfl,fun _ a => a⟩,rfl⟩
  | cons x tail ih =>
    obtain ⟨off,nd⟩ := List.nodup_cons.mp once
    obtain ⟨done,cost⟩ := ih (fun _ m => live _ (.tail _ m)) nd
    have valid : x∈(wire h f tail).ret.keys := done.keys.symm ▸ live _ List.mem_cons_self
    simp only [wire,TimeM.ret_bind,TimeM.time_bind,TimeM.ret_pure,TimeM.time_tick,TimeM.time_pure,
      cost,List.length_cons]
    refine ⟨⟨(set_keys ..).trans done.keys,⟨?_,done.path.copy ?_⟩,?_,?_⟩,by omega⟩
    · exact (set_read valid x f).trans (ite_eq_left ⟨rfl,rfl⟩)
    · intro y m
      rw [set_read valid,ite_eq_right]
      rintro ⟨rfl,_⟩
      exact off m
    · intro y j outside
      rw [set_read valid,ite_eq_right]
      · exact done.frame _ _ (outside.imp_left (fun a b => a (.tail _ b)))
      · rintro ⟨rfl,rfl⟩
        exact outside.elim (fun a => a List.mem_cons_self) (fun a => a rfl)
    · intro y old
      by_cases hit : y=x ∧ (1 : Fin 9)=f
      · refine ⟨tail.head?,?_⟩
        rw [set_read valid,ite_eq_left hit]
        cases tail <;> rfl
      · exact (done.refs _ old).copy ((set_read valid y 1).trans (ite_eq_right hit))

end Difference

end DCH.Merger.Physical.PaperReplace
