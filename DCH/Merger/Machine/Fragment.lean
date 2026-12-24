module

public import DCH.Merger.Machine.SharedHandle
import Mathlib.Tactic

/-! Link fixed-entry, fixed-exit merger fragments on the common source
register file. Each link executes one instruction. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical
open PointerMachine FingerTree.Code FingerTree.Code.Flow FingerTree.Code.Link

structure Fragment where
  length : ℕ
  code : Bytecode length
  first : Fin length
  last : Fin length
  halt : code last=.halt

namespace Fragment

def Runs (P : Fragment) (m n : Memory) (time peak : ℕ) := Trace (withCode P.code)
  ⟨P.first,m.regs,m.heap⟩ ⟨P.last,n.regs,n.heap⟩ time peak

theorem Runs.last_size {P : Fragment} {m n : Memory} {time peak} (r : P.Runs m n time peak) : n.heap.keys.card≤peak := by
  have aux {M : PointerMachine} {s t : M.State} {k a} (tr : Trace M s t k a) : t.heap.keys.card≤a := by
    induction tr with
    | refl => exact le_rfl
    | step _ _ ih => exact ih.trans (le_max_right ..)
    | weaken _ _ hp ih => exact ih.trans hp
  exact aux r

def seq (a b : Fragment) : Fragment where
  length := a.length+b.length
  code := thenCode a.code b.code b.first
  first := left b.length a.first
  last := right a.length b.last
  halt := by rw [right_code,b.halt]; rfl

theorem join {a b : Fragment} {m n t : Memory} {k j p q : ℕ} (x : a.Runs m n k p) (y : b.Runs n t j q) :
    (seq a b).Runs m t (k+1+j) (max (max p n.heap.keys.card) q) := sequence_runs b.first x y a.halt rfl rfl rfl

def straightBlocks (code : List Op) (b : Fin 2) : Block (Fin 2) := if b=0 then ⟨code,.go 1⟩ else ⟨[],.stop⟩

def straight (ops : List Op) : Fragment := ⟨_,instruction (straightBlocks ops),entry _ 0,entry _ 1,
  by exact Flow.halt _ (b:=1) (by simp [straightBlocks]) (by simp [straightBlocks]) ⟨fun _ => .nil,∅⟩⟩

theorem straight_run {ops : List Op} {m n : Memory} (run : runOps m ops=some n) :
    (straight ops).Runs m n (ops.length+1) (m.heap.keys.card+(ops.map Op.allocations).sum) := by
  have go := block (straightBlocks ops) (b:=0) (dst:=1) (m:=m) (n:=n) (by simpa [straightBlocks] using run) rfl
  change Trace (Flow.machine (straightBlocks ops)) (Flow.state _ (entry _ 0) m) (Flow.state _ (entry _ 1) n) _ _
  simpa [straightBlocks] using go

end Fragment
end DCH.Merger.Physical
