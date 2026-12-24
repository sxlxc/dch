module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactDirection
public import DCH.Unified.Merger.TwoPhaseEngine.ForwardRound
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open MergerBands Refine
abbrev Bank := Fin R_tp → Word
def push (i : Fin 32) : Step (R_tp+R_tp) 10 :=
  .copy (Fin.castAdd R_tp (high i)) (Banks.right R_tp R_tp (high i))

def send : Step (R_tp+R_tp) 10 := .seqList [push 6,push 12,push 13]

def pair : TwinCode := .seq (Fin.castAdd R_tp (port 27)) (send.toRoutine (Fin.castAdd R_tp (port 27)))
  (Banks.join (startScan false) (startScan true) (port 27))

def copy (a b : Bank) (i : Fin 32) := Function.update b (high i) (a (high i))

theorem push_exec (a b : Bank) (f : Heap) (i : Fin 32) :
    (push i).exec (Banks.store a b f) = some (Banks.store a (copy a b i) f) := by
  simp only [push,Step.exec,Banks.left_reg,Option.some.injEq]
  suffices eq : ((Banks.store a b f).put (Banks.right R_tp R_tp (high i)) (a (high i))).reg =
      (Banks.store a (copy a b i) f).reg by
    exact congrArg (fun bank => (⟨bank,f⟩ : Twin)) eq
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · have ne : Fin.castAdd R_tp j ≠ Banks.right R_tp R_tp (high i) := by
      intro h
      have eq := congrArg Fin.val h
      change j.val = R_tp + (high i).val at eq
      omega
    simp only [Store.put,Function.update_of_ne ne,Banks.left_reg]
  rw [show Fin.natAdd R_tp j = Banks.right R_tp R_tp j from rfl]
  by_cases h : j = high i
  · subst j;simp only [Store.put,Function.update_self,Banks.right_reg,copy]
  simp only [Store.put,Function.update_of_ne (show Banks.right R_tp R_tp j ≠ Banks.right R_tp R_tp (high i) from fun e => h ((Banks.right R_tp R_tp).injective e)),
    Banks.right_reg,copy,Function.update_of_ne h]

theorem send_runs (s : State) (b : Bank) :
    ∃ a : Bank, (send.toRoutine (Fin.castAdd R_tp (port 27))).Runs
      (Banks.store s.reg b s.heap) (Banks.store s.reg a s.heap) 5 s.size ∧
      ∀ i : Fin 32, i = 6 ∨ i = 12 ∨ i = 13 → a (high i) = bankRegs s i := by
  refine ⟨copy s.reg (copy s.reg (copy s.reg b 6) 12) 13,?_,?_⟩
  · apply (Step.sound _ _ ?_).1
    simp only [send,Step.seqList,Step.exec,push_exec,Option.bind_some]
  intro i hi
  rcases hi with rfl|rfl|rfl <;>
    simp (disch := apply Exact.high_ne;decide) [copy] <;> rfl

end DCH.Unified.Merger.TwoPhaseEngine.Contact
