module
public import DCH.Unified.Merger.DisjointCoreFront.Edit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open TieBookWrapper (Mem Micro Code Split)
open FingerTree24Mut (Step)

namespace Ray

/-- A half-open range of locators, specified by the caches in visit order. -/
inductive Input (f : Heap) (stop : Word) : Word → List ℕ → Prop
  | done : Input f stop stop []
  | cons {i c : ℕ} {r : Row} {cs : List ℕ}
      (more : Word.ptr i ≠ stop) (lk : f.lookup i = some r) (pay : r 2 = .ptr c)
      (tail : Input f stop (r 1) cs) : Input f stop (.ptr i) (c::cs)

/-- Work backwards from the current tail. The list of caches is reversed.
The parameter following is the next pointer of that tail. -/
inductive RowsAt : Heap → Word → Word → Word → List ℕ → Prop
  | nil (following : Word) : RowsAt ∅ .nil .nil following []
  | add {g : Heap} {first prev following : Word} {i c : ℕ} {cs : List ℕ}
      (rest : RowsAt g first prev (.ptr i) cs) (fr : i ∉ g) :
      RowsAt (g.insert i (rayVertex prev following c))
        (if prev = .nil then .ptr i else first) (.ptr i) following (c :: cs)

variable {g f : Heap} {s : Mem} {first last after_ : Word} {cs : List ℕ}

theorem RowsAt.size (r : RowsAt g first last after_ cs) : g.keys.card = cs.length := by
  induction r with
  | nil => simp
  | add _ fr ih =>
    rw [keys_insert_card_of_notMem _ (by rwa [Finmap.mem_keys]),ih,List.length_cons]

def destructor : Destructor 32 := Fields.empty.chain 0

theorem RowsAt.owns (r : RowsAt g first last after_ cs) : destructor.owns last g := by
  induction r with
  | nil => exact Chain.nil
  | @add g first prev following i c cs rest fr ih =>
    rw [← Finmap.empty_union (s₁:=g.insert _ _)]
    exact Chain.cons (r:=rayVertex prev following c) rfl ih fr (TieBookWrapper.emptySep _)

structure Building (f : Heap) (cs : List ℕ) (s : Mem) : Prop where
  rows : ∃ g, Split s.heap g f ∧ RowsAt g (s.reg 3) (s.reg 2) .nil cs
  zero : s.reg 8 = .nil

def push : Micro := .seqList [.read 0 2 5,.read 0 1 0,.alloc 4,
  .write 4 0 2,.write 4 2 5,.ifEq 2 8 (.copy 4 3) (.write 2 1 4),.copy 4 2]

theorem new_row (a : Word) (c : ℕ) :
    Function.update (Function.update (fun _ : Fin 10 => Word.nil) 0 a) 2 (.ptr c) =
      rayVertex a .nil c := by funext j;fin_cases j <;> rfl

theorem extend_row (a : Word) (c i : ℕ) :
    Function.update (rayVertex a .nil c) 1 (.ptr i) = rayVertex a (.ptr i) c := by
  funext j;fin_cases j <;> rfl

end Ray

end DCH.Unified.Merger.DisjointCoreFront
