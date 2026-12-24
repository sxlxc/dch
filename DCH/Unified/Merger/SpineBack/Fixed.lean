module
public import DCH.Unified.Merger.SpineBack.Refresh
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

namespace Fixed
variable {m n : ℕ} {p q : Routine m 10}

def localOp {R L : Type} : Instruction R (Fin 10) L → Bool
  | .alloc .. | .release .. => false
  | _ => true

def InPlace (p : Routine m 10) := ∀ i, localOp (p.code i) = true

theorem seq {j : Fin m} (a : InPlace p) (b : InPlace q) : InPlace (.seq j p q) := by
  intro i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · specialize a k
    cases e : p.code k <;> simp_all [Routine.seq,localOp,FingerTree.Code.Link.rename]
  specialize b k
  cases e : q.code k <;> simp_all [Routine.seq,localOp,FingerTree.Code.Link.rename]

theorem branch {c : Comparison m} (a : InPlace p) (b : InPlace q) :
    InPlace (.branch c p q) := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · cases c <;> rfl
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · specialize a k
    cases e : p.code k <;> simp_all [Routine.branch,localOp,FingerTree.Code.Link.rename]
  specialize b k
  cases e : q.code k <;> simp_all [Routine.branch,localOp,FingerTree.Code.Link.rename]

theorem loop {i j k : Fin m} (a : InPlace p) : InPlace (repeatWhileNeq i j k p) := by
  intro pc
  refine Fin.cases rfl (Fin.cases rfl (fun t => ?_)) pc
  specialize a t
  cases e : p.code t <;> simp_all [repeatWhileNeq,localOp,FingerTree.Code.Link.rename]

theorem bank (a : InPlace p) : InPlace (p.bank n) := by
  intro i
  specialize a i
  cases e : p.code i <;> simp_all [Routine.bank,Instruction.registers,localOp]

theorem join {s : Routine n 10} {i : Fin n} (a : InPlace p) (b : InPlace s) :
    InPlace (Banks.join p s i) := by
  apply seq (bank a)
  intro j
  specialize b j
  cases e : s.code j <;> simp_all [RegisterMap.program,Instruction.registers,localOp]

end Fixed

end DCH.Unified.Merger.SpineBack
