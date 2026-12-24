module

import all DCH.JoinDelete.LocatorStack
public import DCH.JoinDelete.LocatorBatch
public import DCH.Machine.Call
import Mathlib.Tactic

/-! Push writes the upward link only on occurrence rows. Its writes preserve the root visibility field of every scalar coordinate row. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.LocatorStack
open PointerMachine FingerTree.Code Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Local)
open scoped Classical

theorem same_end {R F n p l q : ℕ} {P : Routine R F} {s t u : Store R F}
    (a : P.Runs s t n p) (b : P.Runs s u l q) : t=u := by
  obtain ⟨v,rfl,c,_⟩ := a.call
  obtain ⟨w,rfl,d,_⟩ := b.call
  exact congrArg P.memory (c.unique d).1

def FlagsKept (h k : Storage) :=
  ∀i x,FingerTree.Code.read h i 0=some (.scalar x) →
    FingerTree.Code.read k i 4=FingerTree.Code.read h i 4

theorem push_flags (m : Local) (b a : ℕ) (slots : List ℕ) (stack : Stack m.heap b slots)
    (pos : m.reg 0=.ptr a) (base : FingerTree.Code.read m.heap a 0=some (.ptr b))
    {n : Local} {cost cap : ℕ} (run : (push.code 0).Runs m n cost cap) : FlagsKept m.heap n.heap := by
  let old := nextAt slots .nil
  let z := ((m.put 1 (.ptr b)).put 2 old).put 3 .nil
  let w : Local := ⟨z.reg,patch m.heap a b old⟩
  have top := stack.down.1
  have aL := Finmap.mem_of_lookup_eq_some (fetch base).choose_spec.1
  have bL := Finmap.mem_of_lookup_eq_some (fetch top).choose_spec.1
  obtain ⟨init,work⟩ := patch_exec m a b old pos base top
  change readTop.exec m=some z at init
  change setLinks.exec z=some w at work
  have finish (t : Local) (last : previous.exec w=some t) : n=t := by
    have result : push.exec m=some t := by simp [push,Script.exec,init,work,last]
    exact same_end run (push.sound 0 result).1
  intro i x scalar
  have ne : i≠a := by intro e;subst i;rw [base] at scalar;cases Option.some.inj scalar
  have kept : FingerTree.Code.read w.heap i 4=FingerTree.Code.read m.heap i 4 := by
    rw [show w.heap=patch m.heap a b old from rfl,patch_read aL bL];simp [ne]
  cases eq : slots.head? with
  | none =>
    have end_ : old=.nil := by simp [old,nextAt,eq]
    rw [finish w (by simp [previous,Script.exec,Comparison.target,w,z,Store.put,Function.update,end_])]
    exact kept
  | some j =>
    have end_ : old=.ptr j := by simp [old,nextAt,eq]
    have ptr := stack.bases j (List.mem_of_mem_head? eq)
    have off : i≠j := by intro e;subst i;rw [ptr] at scalar;cases Option.some.inj scalar
    have live : j∈w.heap.keys := by
      simp only [w,patch,set_keys]
      exact Finmap.mem_of_lookup_eq_some (fetch ptr).choose_spec.1
    have put := write_exec w 2 0 j 4 (.ptr a)
      (by simp [w,z,Store.put,Function.update,end_]) pos live
    rw [finish ⟨w.reg,setField w.heap j 4 (.ptr a)⟩
      (by simp [previous,Script.exec,Comparison.target,show w.reg 2=.ptr j from end_,
        show w.reg 3=.nil from rfl,put])]
    simp only [set_read live,off,false_and,ite_false]
    exact kept

end DCH.JoinDelete.Physical.LocatorStack
