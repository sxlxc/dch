module

public import DCH.Perturb.FixedCode
public import DCH.Perturb.Machine.RecordOperands
import Mathlib.Tactic

/-! Read the inputs of a fixed comparison tape from bounded paths through the caller's heap. The cost includes each field read and every scalar instruction. -/

@[expose] public section
noncomputable section
namespace DCH.Perturb.Fixed
open Filter
open scoped Classical Polynomial Topology

open PointerMachine Sparse.Physical Sparse.Physical.ScalarBank
open Sparse.Physical.Template (Binding)
open Merger.Physical.BridgeCode (Script)
variable {A F N : ℕ} (xs : Tape (Fin N))

abbrev file := registers xs.length N (program xs).cap
abbrev register (A : ℕ) (j : Fin N) : Fin (file xs+A) :=
  Fin.castAdd A (input xs.length (program xs).cap j)

def marshal (binding : Fin N → Binding A F) : List (Fin N) → Script (file xs+A) F
  | [] => .skip
  | j::js => .seq (marshal binding js)
    ((binding j).load (Fin.natAdd (file xs)) (register xs A j))

def Stored (v : Fin N → ℝ) (binding : Fin N → Binding A F)
    (m : Store (file xs+A) F) := ∀i,(binding i).value m.extra m.heap=some (.scalar (v i))

theorem marshal_exec (v : Fin N → ℝ) (binding : Fin N → Binding A F) (js : List (Fin N))
    (m : Store (file xs+A) F) (ok : Stored xs v binding m) :
    ∃t,(marshal xs binding js).exec m=some t ∧ t.heap=m.heap ∧ t.extra=m.extra ∧
      ∀j∈js,t.reg (register xs A j)=.scalar (v j) := by
  induction js with
  | nil => exact ⟨m,rfl,rfl,rfl,by simp⟩
  | cons i js ih =>
    obtain ⟨u,first,heap,regs,earlier⟩ := ih
    have read : (binding i).value u.extra u.heap=some (.scalar (v i)) := by
      rw [heap,regs]
      exact ok i
    have next := (binding i).load_ok (Fin.natAdd (file xs)) (register xs A i) u _ read
    refine ⟨u.put (register xs A i) (.scalar (v i)),?_,heap,?_,?_⟩
    · simp only [marshal,Script.exec,first,Option.bind_some,next]
    · refine Eq.trans ?_ regs
      funext k
      have ne : Fin.natAdd (file xs) k≠register xs A i := by
        intro h
        have q := congrArg Fin.val h
        change file xs+k.val=(input xs.length (program xs).cap i).val at q
        have lt : (input xs.length (program xs).cap i).val<file xs := Fin.isLt _
        omega
      exact Function.update_of_ne ne ..
    · intro j hj
      by_cases e : j=i
      · subst j
        simp [Store.put]
      have ne : register xs A j≠register xs A i := by
        intro h
        exact e (Fin.ext (by have q := congrArg Fin.val h;simpa [register,input] using q))
      exact (Function.update_of_ne ne ..).trans (earlier j ((List.mem_cons.mp hj).resolve_left e))

def result (A : ℕ) := Fin.castAdd A (slot N (program xs).cap (tmp xs.length 1))

def routine (binding : Fin N → Binding A F) : Routine (file xs+A) F :=
  Routine.seq (result xs A) ((marshal xs binding (List.finRange N)).code (result xs A))
    (((program xs).routine F).bank A)

def clock (binding : Fin N → Binding A F) :=
  (marshal xs binding (List.finRange N)).cost+1+(program xs).clock

theorem call (v : Fin N → ℝ) (binding : Fin N → Binding A F)
    (m : Store (file xs+A) F) (ok : Stored xs v binding m) :
    ∃t,(routine xs binding).Runs m t (clock xs binding) m.size ∧
      t.heap=m.heap ∧ t.extra=m.extra ∧ t.reg (result xs A)=.scalar (encode (test v xs)) := by
  obtain ⟨u,setup,heap,regs,ready⟩ := marshal_exec xs v binding (List.finRange _) m ok
  have read := ((marshal xs binding (List.finRange _)).sound (result xs A) setup).1
  obtain ⟨w,compute,unchanged,_,answer⟩ := run xs v u.base (fun j => ready j (List.mem_finRange j))
  have bank := Routine.bank_runs _ u.extra compute
  rw [Store.extend_base] at bank
  have size : u.base.size=m.size := by simp [Store.base,Store.size,heap]
  have exec := Routine.seq_runs (result xs A) read bank
  refine ⟨w.extend u.extra,?_,unchanged.trans heap,?_,?_⟩
  · simpa only [size,max_self,routine,clock] using exec
  · funext i
    change Fin.addCases w.reg u.extra (Fin.natAdd (file xs) i)=m.extra i
    simpa using congrFun regs i
  · simpa [Store.extend,result] using answer

end DCH.Perturb.Fixed
