module

public import DCH.Unified.Merger.GuardWindowBridge.Serve
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindowBridge
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands GuardWindow
open FingerTree24Mut (Step)
open scoped Classical

namespace Ports
variable {m n : ℕ}

theorem left (a : Fin m → Word) (b : Fin n → Word) (i : Fin m) (w : Word) (h : Rows 10) :
    Function.update (Banks.store a b h).reg (Fin.castAdd n i) w =
      (Banks.store (Function.update a i w) b h).reg := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · by_cases e : j = i
    · subst j;rw [Function.update_self,Banks.left_reg,Function.update_self]
    rw [Function.update_of_ne (fun (k : Fin.castAdd n j = Fin.castAdd n i) => e (Fin.ext (congrArg (@Fin.val (m+n)) k))),
      Banks.left_reg,Banks.left_reg,Function.update_of_ne e]
  rw [show Fin.natAdd m j = Banks.right m n j from rfl]
  have ne : Banks.right m n j ≠ Fin.castAdd n i := by
    intro e
    have v := congrArg Fin.val e
    change m + j.val = i.val at v
    omega
  rw [Function.update_of_ne ne,Banks.right_reg,Banks.right_reg]

theorem right (a : Fin m → Word) (b : Fin n → Word) (i : Fin n) (w : Word) (h : Rows 10) :
    Function.update (Banks.store a b h).reg (Banks.right m n i) w =
      (Banks.store a (Function.update b i w) h).reg := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · have ne : Fin.castAdd n j ≠ Banks.right m n i := by
      intro e
      have v := congrArg Fin.val e
      change j.val = m + i.val at v
      omega
    rw [Function.update_of_ne ne,Banks.left_reg,Banks.left_reg]
  rw [show Fin.natAdd m j = Banks.right m n j from rfl]
  by_cases e : j = i
  · subst j;rw [Function.update_self,Banks.right_reg,Function.update_self]
  rw [Function.update_of_ne (fun k => e ((Banks.right m n).injective k)),
    Banks.right_reg,Banks.right_reg,Function.update_of_ne e]

def args (r : Fin 16 → Word) (a b : Views.Input) :=
  (Banks.store (Banks.store r (Banks.store a.reg b.reg ∅).reg ∅).reg
    (fun _ : Fin Queue.R => Word.nil) ∅).reg

def saved : Fin ServedWidth := Fin.castAdd Queue.R (Fin.castAdd 32 9)

theorem forward (r : Fin 16 → Word) (a b : Views.Input) (w : Word) :
    Function.update (args r a b) saved w = args (Function.update r 9 w) a b := by
  unfold saved args
  rw [left,left]

open SymbolicCreate
def input : Fin (Direction.Width+16) := Fin.castAdd 16 (Direction.channel cInGuards)

def withHead (a : Direction.Plan) (w : Word) : Direction.Plan :=
  { a with d := Function.update a.d cInGuards w }

theorem load (a : Direction.Plan) (w : Word) :
    Function.update a.ports input w = (withHead a w).ports := by
  unfold input Direction.Plan.ports Direction.channel Renew.args
  rw [left,right,right,right,right]
  rfl

end Ports

end DCH.Unified.Merger.GuardWindowBridge
