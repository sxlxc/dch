module

public import DCH.Hull.ChartLineNumber
import Mathlib.Tactic

/-! Charging the new ticket branch includes advancing the power counter by one multiplication. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Lines
open PointerMachine HeapFrame IntervalTree Parametric Incidence
open IntervalTree.Registry.Native (Lane loc moreExtra fresh fresh_free register addKey)
open BucketMemory.Native (storage loc_mem)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {c b : Config} {h k m frame : Rows 6} {i r a : ℕ} {db : Links}
  {p : Point} {v : Record} {s t : Mem} {d : Book}


variable {n : ℕ}

def advance : Script17 := ops [.assignment (.constant 3 4),.assignment (.arithmetic .mul 15 4 15)]
def first : Code17 := .seq 0 (advance.code 0) (create.bank 2)
def select : Code17 := .branch freshTest first ((reuse.code 0).bank 2)
def enroll : Code17 := .seq 0 (normalize.code 0) select
def advanced (s : Panel) (n : ℕ) := (s.put 4 (.scalar 3)).put 15 (power (n+1))

theorem advance_runs (s : Panel) (num : s.reg 15=power n) :
    (advance.code 0).Runs s (advanced s n) 4 s.size := by
  have ev : advance.exec s=some (advanced s n) := by
    simp [advance,ops,Arithmetic.eval,Script.exec,Atom.exec,Assignment.eval,advanced,
      Store.put,num,power,Perturb.serialExponent,pow_succ,mul_assoc]
  exact (advance.sound 0 ev).1

theorem first_runs (s : Panel) (old : Registry.Native.At c.registry c.extra s.heap db)
    (closed : Registry.Native.Closed c.registry db) (unused : ¬c.line i)
    (ptr : s.reg 14=.ptr a) (rd : s.heap.lookup a=some v) (away : a∉storage c.registry)
    (x : s.reg 1=.scalar p.1) (y : s.reg 2=.scalar p.2)
    (num : s.reg 15=power i) :
    ∃t b,first.Runs s t 63 (s.size+5) ∧ Change c b s.heap t.heap db a i p ∧
      t.reg 3=.ptr (b.registry.nodes.address (.line i)) ∧ t.reg 14=s.reg 14 ∧
      t.reg 15=power (i+1) ∧ t.reg 16=s.reg 16 := by
  let u := advanced s i
  obtain ⟨l,b,go,out,handle,ticket⟩ := create_runs (p:=p) (c:=c)
    (u.base (R:=15) (K:=2)) old closed unused ptr rd away x y
  have bank := create.bank_runs (u.extra (R:=15) (K:=2)) go
  rw [Store.extend_base] at bank
  exact ⟨_,b,(Routine.seq_runs 0 (advance_runs s num) bank).mono le_rfl
    (max_le (Nat.le_add_right ..) le_rfl),out,handle,ticket,rfl,rfl⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Lines
