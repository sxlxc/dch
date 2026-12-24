module

public import DCH.Hull.ChartGrowthStore
import Mathlib.Tactic

/-! Two persistent chart registers track the live set and the number
of insertions in this epoch. Both start null. The first successful
insertion initializes them. Erasure publishes the updated counts and
leaves the survivor and reclamation heads intact. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch
open PointerMachine HeapFrame Parametric
open Merger.Physical.BridgeCode
open scoped Classical

variable {K : ℕ} {b n : ℕ}

def Counted (v : Fin 2 → Word) (b n : ℕ) : Prop :=
  (b=0 ∧ n=0 ∧ v 0=.nil ∧ v 1=.nil) ∨ (v 0=.scalar b ∧ v 1=.scalar n)

abbrev Wide (K : ℕ) := Memory (K+2) 6
def counter (i : Fin 2) : Fin (9+(K+2)) := Fin.natAdd 9 (Fin.natAdd K i)
def counts (s : Wide K) := fun i => s.reg (counter i)

theorem port_ne (i : Fin 9) (j : Fin 2) : port i ≠ counter (K:=K) j := by
  intro eq
  have h := congrArg Fin.val eq
  simp [port,counter] at h
  omega

theorem not_counter (i : Fin (9+K)) (j : Fin 2) : editLayout K 2 i ≠ counter j := by
  intro eq
  have h := congrArg Fin.val eq
  change i.val=9+(K+j.val) at h
  omega

theorem keep_port (i : Fin K) (j : Fin 9) : persistent 2 i ≠ port j := by
  intro eq
  have h := congrArg Fin.val eq
  simp [port,persistent] at h
  omega

theorem port_diff {i j : Fin 9} (h : i≠j) : port (K:=K) i ≠ port j := by
  simp [port,h]

theorem keep_counter (i : Fin K) (j : Fin 2) : persistent 2 i ≠ counter j :=
  not_counter (Fin.natAdd 9 i) j

def grow (K : ℕ) : Script (9+(K+2)) 6 :=
  .seq (assign (.clear (port 0))) (.branch (.equal (counter 1) (port 0))
    (ops [.assignment (.constant 1 (counter 0)),.assignment (.constant 1 (counter 1))])
    (ops [.assignment (.constant 1 (port 0)),
      .assignment (.arithmetic .add (counter 0) (port 0) (counter 0)),
      .assignment (.arithmetic .add (counter 1) (port 0) (counter 1))]))

def shrink (K : ℕ) : Script (9+(K+2)) 6 :=
  ops [.assignment (.constant 1 (port 0)),
    .assignment (.arithmetic .sub (counter 0) (port 0) (counter 0)),
    .assignment (.copy (counter 0) (port 3)),.assignment (.copy (counter 1) (port 4))]

theorem grow_runs (s : Wide K) (old : Counted (counts s) b n) :
    ∃ t, ((grow K).code (port 0)).Runs s t 9 s.size ∧ t.heap=s.heap ∧
      retained (K:=K) (L:=2) t=retained s ∧ Counted (counts t) (b+1) (n+1) := by
  have diff : counter (K:=K) 1 ≠ counter 0 := by simp [counter]
  let put (v : Word) := ((s.put (port 0) v).put (counter 0) (.scalar ↑(b+1))).put
    (counter 1) (.scalar ↑(n+1))
  have run : ∃ v,(grow K).exec s=some (put v) := by
    unfold counts at old
    rcases old with ⟨rfl,rfl,l,r⟩|⟨l,r⟩
    · refine ⟨.nil,?_⟩
      simp [grow,assign,ops,Script.exec,Comparison.target,Atom.exec,Assignment.eval,
        Store.put,Function.update_of_ne (Ne.symm (port_ne _ _)),r,put]
    · refine ⟨.scalar 1,?_⟩
      simp [grow,assign,ops,Script.exec,Comparison.target,Atom.exec,Assignment.eval,Arithmetic.eval,
        Store.put,Function.update_of_ne (Ne.symm (port_ne _ _)),Function.update_of_ne (port_ne _ _),
        Function.update_of_ne diff,l,r,put]
  obtain ⟨v,ok⟩ := run
  refine ⟨_,((grow K).sound (port 0) ok).1,rfl,?_,.inr ?_⟩
  · funext i
    simp [retained,put,Store.put,Function.update_of_ne (keep_port _ _),
      Function.update_of_ne (keep_counter _ _)]
  · simp [counts,put,Store.put,Ne.symm diff]

theorem shrink_runs (s : Wide K) (old : Counted (counts s) (b+1) n) :
    ∃ t, ((shrink K).code (port 0)).Runs s t 8 s.size ∧ t.heap=s.heap ∧
      retained (K:=K) (L:=2) t=retained s ∧ Counted (counts t) b n ∧
      t.reg (port 3)=.scalar b ∧ t.reg (port 4)=.scalar n ∧
      t.reg (port 5)=s.reg (port 5) ∧ t.reg (port 6)=s.reg (port 6) := by
  unfold counts at old
  obtain ⟨l,r⟩ := old.resolve_left (by simp)
  have diff : counter (K:=K) 1 ≠ counter 0 := by simp [counter]
  let t := (((s.put (port 0) (.scalar 1)).put (counter 0) (.scalar b)).put
    (port 3) (.scalar b)).put (port 4) (.scalar n)
  have ok : (shrink K).exec s=some t := by
    simp [shrink,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,
      Function.update_of_ne (Ne.symm (port_ne _ _)),Function.update_of_ne diff,l,r,t]
  refine ⟨_,((shrink K).sound (port 0) ok).1,rfl,?_,.inr ?_,?_⟩
  · funext i
    simp [retained,t,Store.put,Function.update_of_ne (keep_port _ _),
      Function.update_of_ne (keep_counter _ _)]
  · simp [counts,t,Store.put,Function.update_of_ne (Ne.symm (port_ne _ _)),
      Function.update_of_ne diff,r]
  · simp [t,Store.put,Function.update_of_ne (port_ne _ _),port_diff]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch
