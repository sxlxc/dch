module

public import DCH.Parametric.TicketTreeIntern
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Translate the actual descent and insertion clocks to the fixed epoch
charge using the historical ticket count. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


def factor := 3*(hop.cost+2+pointProbe.insertionRate)+34

theorem cost_le {h d b} (rep : At h d b) : cost d ≤ factor*logBudget b.next := by
  have pos : 1≤logBudget b.next := Nat.le_add_right ..
  have le : d.tree.depth+1≤3*logBudget b.next := by have := rep.depth; omega
  have down := Nat.mul_le_mul_left (hop.cost+2+pointProbe.insertionRate) le
  unfold cost toll fee factor
  nlinarith only [down,pos]

theorem price {h d b} (rep : At h d b) {j : ℕ} (limit : b.next≤2^(j+1)) :
    cost d ≤ 3*factor*(j+1) := by
  have cap : b.next+1≤2^(j+2) := by
    rw [pow_succ]
    have : 0<2^(j+1) := by positivity
    omega
  have log : logBudget b.next≤3*(j+1) := by
    have := Nat.clog_le_of_le_pow cap
    unfold logBudget; omega
  exact (cost_le rep).trans ((Nat.mul_le_mul_left _ log).trans_eq (by ring))

theorem Ready.answer {t e b p} (r : Ready t e b p) :
    ∃ i∈e.ids, t.reg 18=.ptr i ∧
      t.heap.lookup i=some (payload (toLex p,b.tag p) (e.owner i)) := by
  obtain ⟨i,m,w,entry⟩ := r.located
  exact ⟨i,m,w.2.2,by rw [←entry];exact r.valid.rows _ m⟩

end DCH.Parametric.Outer.Catalog.TicketTree
