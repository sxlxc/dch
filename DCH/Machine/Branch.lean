module

public import DCH.Machine.Routine
import Mathlib.Tactic

/-! Conditional transfer and primitive register operations for finite
query and update routines. The algebraic instructions have no heap cost. -/

@[expose] public section
noncomputable section
namespace DCH.PointerMachine
open FingerTree.Code.Flow

inductive Comparison (R : ℕ) where
  | equal (x y : Fin R)
  | less (x y : Fin R)

def Comparison.target (c : Comparison R) (m : Store R F) : Option Bool :=
  match c with
  | .equal x y => some (decide (m.reg x=m.reg y))
  | .less x y => do
    let .scalar a := m.reg x | none
    let .scalar b := m.reg y | none
    return decide (a < b)

def Comparison.instr (c : Comparison R) (yes no : α) : Instruction (Fin R) (Fin F) α :=
  match c with
  | .equal x y => .equal x y yes no
  | .less x y => .less x y yes no

namespace Routine
def branch (c : Comparison R) (P Q : Routine R F) : Routine R F where
  labels := P.labels+Q.labels+1
  first := 0
  code := Fin.cases (c.instr (Fin.castAdd Q.labels P.first).succ (Fin.natAdd P.labels Q.first).succ)
    (Fin.addCases (fun i => FingerTree.Code.Link.rename (fun j => (Fin.castAdd Q.labels j).succ) (P.code i))
      (fun i => FingerTree.Code.Link.rename (fun j => (Fin.natAdd P.labels j).succ) (Q.code i)))

private theorem enter_branch (c : Comparison R) (P Q : Routine R F) (s : Store R F) (b : Bool) (ok : c.target s=some b) :
    let W := branch c P Q
    W.machine.step (W.state W.first s)=some (W.state (if b then (Fin.castAdd Q.labels P.first).succ
      else (Fin.natAdd P.labels Q.first).succ) s) := by
  cases c with
  | equal x y =>
    by_cases same : s.reg x=s.reg y <;> simp_all [branch,state,machine,Comparison.instr,PointerMachine.step,Comparison.target]
  | less x y =>
    cases hx : s.reg x <;> cases hy : s.reg y <;> simp [Comparison.target,hx,hy] at ok
    subst b
    simp [branch,state,machine,Comparison.instr,PointerMachine.step,hx,hy]

theorem branch_runs {c : Comparison R} {P Q : Routine R F} {s t : Store R F} {b k peak}
    (test : c.target s=some b) (run : (if b then P else Q).Runs s t k peak) :
    (branch c P Q).Runs s t (k+1) (max s.size peak) := by
  let W := branch c P Q
  let l := fun i : Fin P.labels => (Fin.castAdd Q.labels i).succ
  let r := fun i : Fin Q.labels => (Fin.natAdd P.labels i).succ
  have enter := enter_branch c P Q s b test
  cases b with
  | true =>
    change P.Runs s t k peak at run
    obtain ⟨a,done_,walk⟩ := run
    have next := lift_trace P W l (fun _ _ => by simp [W,l,branch]) walk
    exact ⟨l a,by simp [branch,l,done_,FingerTree.Code.Link.rename],Trace.step enter next⟩
  | false =>
    change Q.Runs s t k peak at run
    obtain ⟨a,done_,walk⟩ := run
    have next := lift_trace Q W r (fun _ _ => by simp [W,r,branch]) walk
    exact ⟨r a,by simp [branch,r,done_,FingerTree.Code.Link.rename],Trace.step enter next⟩

end Routine

inductive Assignment (R : ℕ) where
  | clear (dst : Fin R)
  | constant (v : ℝ) (dst : Fin R)
  | copy (src dst : Fin R)
  | arithmetic (op : Arithmetic) (x y dst : Fin R)

def Store.put (s : Store R F) (dst : Fin R) (w : Word) : Store R F :=
  {s with reg := Function.update s.reg dst w}

def Assignment.eval (a : Assignment R) (s : Store R F) : Option (Store R F) :=
  match a with
  | .clear d => some (s.put d .nil)
  | .constant v d => some (s.put d (.scalar v))
  | .copy x d => some (s.put d (s.reg x))
  | .arithmetic op x y d => do
    let .scalar u := s.reg x | none
    let .scalar v := s.reg y | none
    return s.put d (.scalar (op.eval u v))

def Assignment.instr (a : Assignment R) (n : α) : Instruction (Fin R) (Fin F) α :=
  match a with
  | .clear d => .clear d n
  | .constant v d => .constant v d n
  | .copy x d => .copy x d n
  | .arithmetic op x y d => .arithmetic op x y d n

def Assignment.routine (a : Assignment R) (F : ℕ) : Routine R F :=
  ⟨2,0,fun i => if i=0 then a.instr 1 else .halt⟩

theorem Assignment.runs {a : Assignment R} {s t : Store R F} (ok : a.eval s=some t) :
    (a.routine F).Runs s t 1 s.size := by
  let P := a.routine F
  let last : Fin P.labels := (1 : Fin 2)
  have step : P.machine.step (P.state P.first s)=some (P.state last t) ∧ t.heap=s.heap := by
    cases a with
    | arithmetic op x y dst =>
      cases hx : s.reg x <;> cases hy : s.reg y <;> simp [eval,hx,hy] at ok
      subst t
      simp [P,last,routine,Routine.machine,Routine.state,instr,PointerMachine.step,hx,hy,Store.put]
    | clear _ | constant _ _ | copy _ _ =>
      simp [eval] at ok
      subst t
      simp [P,last,routine,Routine.machine,Routine.state,instr,PointerMachine.step,Store.put]
  refine ⟨last,by simp [last,routine],(Trace.step step.1 (Trace.refl _)).weaken le_rfl ?_⟩
  simp [Routine.state,step.2,Store.size]

end DCH.PointerMachine
