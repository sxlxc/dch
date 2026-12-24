module
public import DCH.Unified.Merger.MergerBands.Project
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackPrep
open PointerMachine HeapFrame MergerBands
open FingerTree24Mut (Step)
open scoped Classical

/-- Register-only expressions evaluated against an unchanged source bank. -/
inductive Source (m : ℕ) where
  | nil
  | zero
  | copy (src : Fin m)
  | ifNil (src : Fin m) (yes no : Source m)

namespace Source
variable {m n : ℕ}

def first (i : Fin m) (next : Source m) : Source m := .ifNil i next (.copy i)

def map (f : Fin m → Fin n) : Source m → Source n
  | .nil => .nil
  | .zero => .zero
  | .copy i => .copy (f i)
  | .ifNil i a b => .ifNil (f i) (a.map f) (b.map f)

def value (r : Fin m → Word) : Source m → Word
  | .nil => .nil
  | .zero => .scalar 0
  | .copy i => r i
  | .ifNil i a b => if r i = .nil then a.value r else b.value r

@[simp] theorem value_map (f : Fin m → Fin n) (r : Fin n → Word) (e : Source m) :
    (e.map f).value r = e.value (r ∘ f) := by
  induction e <;> simp [map, value, Function.comp_def, *]

def instruction (nil : Fin m) (dst : Fin n) : Source m → Step (m+n) 10
  | .nil => .clear (Banks.right m n dst)
  | .zero => .const 0 (Banks.right m n dst)
  | .copy i => .copy (Fin.castAdd n i) (Banks.right m n dst)
  | .ifNil i a b => .ifEq (Fin.castAdd n i) (Fin.castAdd n nil)
      (a.instruction nil dst) (b.instruction nil dst)

theorem exec (r : Fin m → Word) (d : Fin n → Word) {nil : Fin m} (hn : r nil = .nil)
    (dst : Fin n) (e : Source m) (h : Rows 10) :
    (e.instruction nil dst).exec (Banks.store r d h) =
      some (Banks.store r (Function.update d dst (e.value r)) h) := by
  induction e with
  | nil => simp [instruction,value,Step.exec,Banks.put_right]
  | zero => simp [instruction,value,Step.exec,Banks.put_right]
  | copy i => simp [instruction,value,Step.exec,Banks.put_right]
  | ifNil i a b ihA ihB =>
    by_cases hi : r i = .nil <;> simp [instruction,value,Step.exec,hn,hi,ihA,ihB]

@[simp] theorem allocs (nil : Fin m) (dst : Fin n) (e : Source m) :
    (e.instruction nil dst).allocs = 0 := by
  induction e <;> simp [instruction, Step.allocs, *]

end Source

end DCH.Unified.Merger.PhysMergerFinal.BackPrep
