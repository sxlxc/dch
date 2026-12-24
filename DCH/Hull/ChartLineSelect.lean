module

public import DCH.Hull.ChartLineAdvance
import Mathlib.Tactic

/-! Execute the new-line or reused-line path selected by the ticket exponent. Both return the same descriptor and counter convention. -/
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

def next (n i : ℕ) := if n=i then n+1 else n

theorem select_runs (s : Panel) (old : Registry.Native.At c.registry c.extra s.heap db)
    (closed : Registry.Native.Closed c.registry db)
    (ptr : s.reg 14=.ptr a) (rd : s.heap.lookup a=some v) (away : a∉storage c.registry)
    (x : s.reg 1=.scalar p.1) (y : s.reg 2=.scalar p.2)
    (num : s.reg 15=power n) (id_ : s.reg 16=power i)
    (new_ : n=i → ¬c.line i) (prior : n≠i → Connection c s.heap a i p) :
    ∃t b,select.Runs s t 64 (s.size+5) ∧ Change c b s.heap t.heap db a i p ∧
      t.reg 3=.ptr (b.registry.nodes.address (.line i)) ∧ t.reg 14=s.reg 14 ∧
      t.reg 15=power (next n i) ∧ t.reg 16=power i := by
  by_cases eq : n=i
  · subst n
    have yes : freshTest.target s=some true := by simp [freshTest,Comparison.target,num,id_]
    obtain ⟨t,b,go,out,handle,ticket,pow,ex⟩ :=
      first_runs (p:=p) (c:=c) s old closed (new_ rfl) ptr rd away x y num
    exact ⟨t,b,(Routine.branch_runs (Q:=(reuse.code 0).bank 2) yes go).mono le_rfl
      (max_le (Nat.le_add_right ..) le_rfl),out,handle,ticket,by simpa [next] using pow,ex.trans id_⟩
  · have no : freshTest.target s=some false := by
      simp [freshTest,Comparison.target,num,id_,power_inj.ne eq]
    obtain ⟨t,go,out,handle,ticket⟩ := reuse_runs (s.base (R:=15) (K:=2)) old closed ptr (prior eq)
    have bank := (reuse.code 0).bank_runs (s.extra (R:=15) (K:=2)) go
    rw [Store.extend_base] at bank
    exact ⟨_,c,(Routine.branch_runs (P:=first) no bank).mono (by decide)
      (max_le (Nat.le_add_right ..) (Nat.le_add_right ..)),out,handle,ticket,
      by rw [next,ite_eq_right eq];exact num,id_⟩

theorem enroll_runs (s : Panel) (old : Registry.Native.At c.registry c.extra s.heap db)
    (closed : Registry.Native.Closed c.registry db)
    (ptr : s.reg 14=.ptr a) (rd : s.heap.lookup a=some v) (away : a∉storage c.registry)
    (x : s.reg 1=.scalar p.1) (y : s.reg 2=.scalar p.2)
    (num : Number (s.reg 15) n) (id_ : v 3=power i)
    (new_ : n=i → ¬c.line i) (prior : n≠i → Connection c s.heap a i p) :
    ∃t b,enroll.Runs s t 71 (s.size+5) ∧ Change c b s.heap t.heap db a i p ∧
      t.reg 3=.ptr (b.registry.nodes.address (.line i)) ∧ t.reg 14=s.reg 14 ∧
      t.reg 15=power (next n i) ∧ t.reg 16=power i := by
  have init_ := read_power s ptr rd id_ num
  obtain ⟨t,b,go,out,handle,ticket,pow,ex⟩ :=
    select_runs (p:=p) (n:=n) (i:=i) (c:=c) (loaded s i n) old closed ptr rd away x y rfl rfl new_ prior
  exact ⟨t,b,(Routine.seq_runs 0 init_ go).mono le_rfl
    (max_le (Nat.le_add_right ..) le_rfl),out,handle,ticket,pow,ex⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Lines
