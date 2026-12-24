module

public import DCH.Parametric.TicketTreeProbe
import all Batteries.Recycling.RBTree.Depth
import Mathlib.Tactic

/-! Read-only dictionary descent. The input point, epoch counters and
saved root survive. On a match, register five receives the immutable row. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


abbrev Data := Key × ℕ

def result (ids : Finset ℕ) (read : Word → Data) (w : Word) : Option Data → Prop
  | none => w=.nil
  | some x => (∃i∈ids, w=.ptr i) ∧ read w=x

def held (s u : Mem) := u.heap=s.heap ∧
  ∀ j : Fin 16, 6≤j.val → j≠12 → u.reg j=s.reg j

def answer (hit : Bool) : Code :=
  .seq (assign (if hit then .copy 1 5 else .clear 5)) finishSearch

def hop : Code := .branch (.equal 0 15) (answer false)
  (.seq fetch (test (answer true) (load 0 2 0) (load 0 3 0)))

def seek : Routine 16 4 := .repeatWhile descentTest 0 (hop.code 0)

theorem finished (s t : Mem) (ev : hop.exec s=some t) (st : s.reg 12=.nil)
    (zero : s.reg 15=.nil) (ok : held s t) (done_ : t.reg 12=.scalar 1) :
    seek.Runs s t (hop.cost+2+1) s.size := by
  have yes : descentTest.target s=some true := by simp [descentTest,Comparison.target,st,zero]
  have no : descentTest.target t=some false := by
    simp [descentTest,Comparison.target,done_,ok.2 15 (by decide) (by decide),zero]
  have go := Routine.while_step yes (hop.sound 0 ev).1 (Routine.while_done (reg:=0) (body:=hop.code 0) no)
  exact go.mono le_rfl (by simp [Store.size,ok.1])

theorem held.fetch (s : Mem) (a : ℕ) (k : Key) : held s (fetched s a k) :=
  ⟨rfl,fun i hi _ => fetched_reg s a k i (by omega)⟩

theorem held.put {s t : Mem} (h : held s t) {j : Fin 16} (w : Word) (lo : j.val<6 ∨ j=12) :
    held s (t.put j w) := by
  refine ⟨h.1,fun i hi ne => (Function.update_of_ne ?_ ..).trans (h.2 i hi ne)⟩
  intro eq;subst j;omega

theorem held.trans {s t u : Mem} (a : held s t) (b : held t u) : held s u :=
  ⟨b.1.trans a.1,fun i hi ne => (b.2 i hi ne).trans (a.2 i hi ne)⟩

theorem held.args_ {s t : Mem} {k : Key} (h : held s t) (arg : args (s.reg 6) (s.reg 13) k) :
    args (t.reg 6) (t.reg 13) k := by
  rw [h.2 6 (by decide) (by decide),h.2 13 (by decide) (by decide)]
  exact arg

end DCH.Parametric.Outer.Catalog.TicketTree
