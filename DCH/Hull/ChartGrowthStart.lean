module

public import DCH.Hull.ChartGrowthRelease
import Mathlib.Tactic

/-! Copy both heads and the live count before clearing the entire editor bank.
No caller memory and no dynamic allocation are needed for this setup. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth
open PointerMachine HeapFrame Parametric
open Merger.Physical.BridgeCode
open scoped Classical

variable {K : ℕ} {H : Type} {D : ℕ → ℕ} {hp : Parametric.Heap H D} {X : Index hp}

def remember : Script ((9+K)+4) 6 := ops [
  .assignment (.copy (io 6) (aux 0)),.assignment (.copy (io 5) (aux 1)),
  .assignment (.copy (io 3) (aux 2)),.assignment (.constant 0 (aux 3))]

def start (K : ℕ) : Code K :=
  .seq (io 0) (remember.code (io 0))
    (((ClearRegisters.code (List.finRange (9+K))).code (port 0)).bank 4)

theorem start_runs (s : Buffer K) {ps : List Point} (entries : Entries s.heap (s.reg (io 5)) ps)
    (num : s.reg (io 3)=.scalar ps.length) :
    ∃ a, (start K).Runs s a (2*K+27) s.size ∧ a.heap=s.heap ∧
      a.base.extra=(fun _ => .nil) ∧ Cursor s.heap a ps (s.reg (io 6)) := by
  let b := ((s.put (aux 0) (s.reg (io 6))).put (aux 1) (s.reg (io 5))).put (aux 2)
  let u := (b (.scalar ps.length)).put (aux 3) (.scalar 0)
  have exec : remember.exec s=some u := by
    simp [remember,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,
      Function.update_of_ne (sep _ _),num,u,b]
  have cur : Cursor s.heap u ps (s.reg (io 6)) := by
    constructor <;> simp [u,b,Store.put,Function.update,entries]
  let clear := (ClearRegisters.code (F:=6) (List.finRange (9+K))).code (port 0)
  have run := clear.bank_runs u.extra (ClearRegisters.runs u.base _ _)
  rw [Store.extend_base] at run
  have go := Routine.seq_runs (io 0) (remember.sound (io 0) exec).1 run
  refine ⟨_,go.mono ?_ (max_le le_rfl le_rfl),rfl,?_,cur.bank _⟩
  · change 8+1+2*(List.finRange (9+K)).length≤_
    rw [List.length_finRange];omega
  · rw [Store.base_extend]
    funext i
    simp [Store.extra,ClearRegisters.clean]

end DCH.Primal.Physical.ChartIndex.Growth
