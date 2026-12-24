module

public import DCH.Perturb.Machine.Template
public import DCH.Merger.Machine.BridgeScript
import Mathlib.Tactic

/-! Marshal a bounded predicate from ordinary input words and successive
record fields. Each path starts at a caller register or a fixed scalar.
Following a historical key uses its actual saved pointers. -/
@[expose] public section
noncomputable section
namespace DCH.Perturb.Sparse.Physical.Template
open PointerMachine Filter
open Merger.Physical.BridgeCode (Atom Script)
open scoped Classical

inductive Binding (A F : ℕ)
  | arg (i : Fin A)
  | const (v : ℝ)
  | field (base : Binding A F) (j : Fin F)

namespace Binding
def value (args : Fin A → Word) (h : Finmap (fun _ : ℕ => Fin F → Word)) : Binding A F → Option Word
  | .arg i => some (args i)
  | .const v => some (.scalar v)
  | .field b f => do
    let .ptr a ← b.value args h | none
    let row ← h.lookup a
    pure (row f)

def load (args : Fin A → Fin R) (dst : Fin R) : Binding A F → Script R F
  | .arg i => .atom (.assignment (.copy (args i) dst))
  | .const v => .atom (.assignment (.constant v dst))
  | .field b f => .seq (b.load args dst) (.atom (.read dst f dst))

theorem load_ok (b : Binding A F) (src : Fin A→Fin R) (dst : Fin R) (s : Store R F) (w : Word)
    (h : b.value (fun i => s.reg (src i)) s.heap=some w) :
    (b.load src dst).exec s=some (s.put dst w) := by
  induction b generalizing w with
  | arg i => simp [value] at h;subst w;rfl
  | const v => simp [value] at h;subst w;rfl
  | field b f ih =>
    cases get : b.value (fun i => s.reg (src i)) s.heap with
    | none => simp [value,get] at h
    | some v =>
      cases v with
      | nil | scalar _ => simp [value,get] at h
      | ptr a =>
        cases row : s.heap.lookup a with
        | none => simp [value,get,row] at h
        | some r =>
          have eq : r f=w := by simpa [value,get,row] using h
          subst w
          simp [load,Script.exec,ih _ get,Atom.exec,Store.put,row,Function.update_idem]

end Binding

namespace Form

abbrev file (E : Form P) := ScalarBank.registers E.expand.length (arity P) E.table.cap

def operand (E : Form P) (A : ℕ) (j : Fin (arity P)) : Fin (E.file+A) :=
  Fin.castAdd A (ScalarBank.input E.expand.length E.table.cap j)

def marshal (E : Form P) (bindings : Fin (arity P) → Binding A F) : List (Fin (arity P)) → Script (E.file+A) F
  | [] => .skip
  | j::xs => .seq (E.marshal bindings xs) ((bindings j).load (Fin.natAdd E.file) (E.operand A j))

def Resolves (E : Form P) (r : Operands P) (binds : Fin (arity P) → Binding A F)
    (s : Store (E.file+A) F) := ∀ i, (binds i).value s.extra s.heap=some (.scalar (r.values i))

theorem marshal_ok (E : Form P) (r : Operands P) (binds : Fin (arity P) → Binding A F) (xs : List (Fin (arity P)))
    (s : Store (E.file+A) F) (ok : E.Resolves r binds s) :
    ∃ t, (E.marshal binds xs).exec s=some t ∧ t.heap=s.heap ∧ t.extra=s.extra ∧
      ∀ j∈xs, t.reg (E.operand A j)=.scalar (r.values j) := by
  induction xs with
  | nil => exact ⟨s,rfl,rfl,rfl,by simp⟩
  | cons j xs ih =>
    obtain ⟨u,first,he,regs,kept⟩ := ih
    have read : (binds j).value u.extra u.heap=some (.scalar (r.values j)) := by rw [he,regs]; exact ok j
    have nxt := (binds j).load_ok (Fin.natAdd E.file) (E.operand A j) u _ read
    refine ⟨u.put (E.operand A j) (.scalar (r.values j)),by simp only [marshal,Script.exec,first,Option.bind_some,nxt],he,?_,?_⟩
    · refine Eq.trans ?_ regs
      funext i
      have ne : Fin.natAdd E.file i ≠ E.operand A j := by
        intro h
        have q := congrArg Fin.val h
        change E.file+i.val=(ScalarBank.input E.expand.length E.table.cap j).val at q
        have lt : (ScalarBank.input E.expand.length E.table.cap j).val < E.file := Fin.isLt _
        omega
      exact Function.update_of_ne ne ..
    · intro k hk
      by_cases eq : k=j
      · subst k; simp [Store.put]
      · have ne : E.operand A k≠E.operand A j := by
          intro h;apply eq;exact Fin.ext (by have e := congrArg Fin.val h;simpa [operand,ScalarBank.input] using e)
        exact (Function.update_of_ne ne ..).trans (kept k ((List.mem_cons.mp hk).resolve_left eq))

def fromRecords (E : Form P) (binds : Fin (arity P) → Binding A F) : Routine (E.file+A) F :=
  let root : Fin (E.file+A) := Fin.castAdd A (ScalarBank.slot (arity P) E.table.cap (tmp E.expand.length 0))
  Routine.seq root ((E.marshal binds (List.finRange _)).code root) ((E.table.routine F).bank A)

def recordClock (E : Form P) (binds : Fin (arity P) → Binding A F) :=
  (E.marshal binds (List.finRange _)).cost+1+E.table.clock

theorem native_records (E : Form P) (r : Operands P) (tag : Point→ℕ)
    (ex : ∀ i,r.power i=serialExponent 3 (tag (r.point i)))
    (binds : Fin (arity P) → Binding A F) (s : Store (E.file+A) F) (ok : E.Resolves r binds s) :
    ∃ t o, (E.fromRecords binds).Runs s t (E.recordClock binds) s.size ∧ t.heap=s.heap ∧ t.extra=s.extra ∧
      t.reg (Fin.castAdd A (ScalarBank.slot _ _ (tmp E.expand.length 1)))=.scalar (encode o) ∧
      ∀ᶠ η in PositiveLimit, HasSign o (((E.instantiate r).poly tag).eval η) := by
  let root : Fin (E.file+A) := Fin.castAdd A (ScalarBank.slot (arity P) E.table.cap (tmp E.expand.length 0))
  obtain ⟨u,setup,he,regs,ready⟩ := E.marshal_ok r binds (List.finRange _) s ok
  have load := ((E.marshal binds (List.finRange _)).sound root setup).1
  obtain ⟨v,o,compare,hv,_,answer,right⟩ := E.native r tag ex u.base (fun j => ready j (List.mem_finRange j))
  have run := Routine.bank_runs _ u.extra compare
  rw [Store.extend_base] at run
  have size : u.base.size=s.size := by simp [Store.base,Store.size,he]
  have call := Routine.seq_runs root load run
  refine ⟨v.extend u.extra,o,?_,hv.trans he,?_,?_,right⟩
  · simpa only [size,max_self,fromRecords,recordClock,root] using call
  · funext i
    change Fin.addCases v.reg u.extra (Fin.natAdd E.file i)=s.extra i
    simpa using congrFun regs i
  · simpa [Store.extend] using answer

end Form
end DCH.Perturb.Sparse.Physical.Template
