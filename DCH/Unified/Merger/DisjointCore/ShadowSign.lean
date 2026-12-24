module
public import DCH.Unified.Merger.DisjointCore.ShadowTape
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Shadow
open PointerMachine DCH.Merger.Physical.BridgeCode PerturbCmp
open scoped Classical

open Perturb.Fixed
variable {k : ℕ} {ports : Fin k → Slot} {s : State} {ps : Fin k → TaggedPoint}

def output (b : Bool) : Code :=
  if b then literal 1 14 else .atom (.assignment (.clear 14))
def bit (b : Bool) : Word := if b then .scalar 1 else .nil

def Returns (c : Code) (s : State) (b : Bool) :=
  ∃ t, c.exec s = some t ∧ Stable s t ∧ t.reg 14 = bit b

theorem output_exec (s : State) (b : Bool) : Returns (output b) s b := by
  refine ⟨_,?_,(Stable.refl s).put 14 (bit b) (by decide),rfl⟩
  cases b <;> rfl

def accepts (neg : Bool) (o : Ordering) := if neg then o != .gt else o != .lt

def scan (ports : Fin k → Slot) (neg : Bool) : Tape (Index k) → Code
  | [] => output true
  | p::xs => .seq (coeff ports p) (.seq (literal 0 11)
    (.branch (.less 10 11) (output neg)
      (.branch (.less 11 10) (output (!neg)) (scan ports neg xs))))

theorem scan_exec (h : Loaded ports s ps) (neg : Bool) (xs : Tape (Index k)) :
    Returns (scan ports neg xs) s (accepts neg (test (packArgs ps) xs)) := by
  induction xs generalizing s with
  | nil => cases neg <;> exact output_exec s true
  | cons p xs ih =>
    obtain ⟨u,go,keep,out⟩ := coeff_exec h p
    let v := u.put 11 (.scalar 0)
    have fixed := keep.put 11 (.scalar 0) (by decide)
    let x := MvPolynomial.eval (packArgs ps) p
    have lt : (Comparison.less 10 11).target v = some (decide (x < 0)) := by
      simp +decide [v,Store.put,Comparison.target,out,x]
    have gt : (Comparison.less 11 10).target v = some (decide (0 < x)) := by
      simp +decide [v,Store.put,Comparison.target,out,x]
    unfold Returns
    rw [scan,test_cons]
    simp only [Script.exec,go,Option.bind_some,show (literal 0 11).exec u = some v from rfl,
      lt,gt,decide_eq_true_eq]
    by_cases a : x < 0
    · obtain ⟨t,e,k,y⟩ := output_exec v neg
      rw [ite_eq_left a,ite_eq_left a]
      exact ⟨t,e,fixed.trans k,by cases neg <;> exact y⟩
    rw [ite_eq_right a,ite_eq_right a]
    by_cases b : 0 < x
    · obtain ⟨t,e,k,y⟩ := output_exec v (!neg)
      rw [ite_eq_left b,ite_eq_left b]
      exact ⟨t,e,fixed.trans k,by cases neg <;> exact y⟩
    rw [ite_eq_right b,ite_eq_right b]
    obtain ⟨t,e,k,y⟩ := ih (h.move fixed)
    exact ⟨t,e,fixed.trans k,y⟩

def check (P : MvPolynomial (Fin k × Bool) ℝ) (ports : Fin k → Slot) (neg : Bool) :=
  scan ports neg (predTape P)

theorem check_exec (P : MvPolynomial (Fin k × Bool) ℝ) (h : Loaded ports s ps) (neg : Bool) :
    Returns (check P ports neg) s (accepts neg (decidePred P ps)) :=
  scan_exec h neg _

/-- The native routine and the bounded-register evaluation consume the
same compiled tape. The splitter bank has a fixed width independent of P. -/
theorem same_predicate (P : MvPolynomial (Fin k × Bool) ℝ) (h : Loaded ports s ps)
    (neg : Bool) (u : Store (predRegs P) 10)
    (a : ArgsLoaded (by unfold predRegs;omega) ps u) :
    ∃ v o, (predRoutine P).Runs u v (predClock P) u.size ∧
      v.reg outReg = .scalar (Perturb.Sparse.Physical.encode o) ∧
      Returns (check P ports neg) s (accepts neg o) := by
  obtain ⟨v,r,_,_,e⟩ := predRoutine_runs P ps u a
  exact ⟨_,_,r,e,check_exec P h neg⟩

end DCH.Unified.Merger.DisjointCore.Shadow
