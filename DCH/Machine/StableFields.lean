module

public import DCH.Machine.RecordCall
public import DCH.Machine.RegisterMap
public import DCH.Merger.Machine.BridgeScript
import Mathlib.Tactic

/-! Finite routines without allocation preserve the extra fields of every
record throughout a run on a wider heap. This covers branching scripts
inside a pointer-chasing loop. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.RecordFields
open FingerTree.Code.Flow FingerTree.Code.Link Merger.Physical.BridgeCode
open scoped Classical

def Allowed (grow : Bool) : Instruction R F L→Prop
  | .alloc .. => grow=true
  | .release .. => grow=false
  | _ => True
def Effect (grow : Bool) (P : Routine R F) := ∀pc,Allowed grow (P.code pc)

private theorem renamed (f : L→K) (op : Instruction R F L) (ok : Allowed grow op) : Allowed grow (rename f op) := by
  cases op <;> exact ok

private theorem test (c : Comparison R) (l r : L) : Allowed grow (c.instr (F:=F) l r) := by cases c <;> trivial

theorem Effect.seq {P Q : Routine R F} (stable : Effect grow P) (other : Effect grow Q) (r : Fin R) : Effect grow (Routine.seq r P Q) := by
  intro pc;refine Fin.addCases (fun i => ?_) (fun i => ?_) pc
  · simp only [Routine.seq,Fin.addCases_left]
    have h := stable i
    cases op : P.code i <;> simp_all [Allowed,rename]
  · simp only [Routine.seq,Fin.addCases_right];exact renamed _ _ (other i)

theorem Effect.branch {P Q : Routine R F} (stable : Effect grow P) (other : Effect grow Q) (c : Comparison R) :
    Effect grow (Routine.branch c P Q) := by
  intro pc;refine Fin.cases ?_ (fun i => ?_) pc
  · exact test c _ _
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Routine.branch,Fin.cases_succ,Fin.addCases_left];exact renamed _ _ (stable j)
    · simp only [Routine.branch,Fin.cases_succ,Fin.addCases_right];exact renamed _ _ (other j)

theorem Effect.loop {P : Routine R F} (stable : Effect grow P) (c : Comparison R) (r : Fin R) :
    Effect grow (Routine.repeatWhile c r P) := by
  intro pc;refine Fin.cases (test c _ _) (fun i => Fin.cases ?_ (fun j => ?_) i) pc
  · trivial
  · simp only [Routine.repeatWhile,Fin.cases_succ]
    have h := stable j
    cases op : P.code j <;> simp_all [Allowed,rename]

theorem script_effect (grow : Bool) (C : Script R F) (r : Fin R) : Effect grow (C.code r) := by
  induction C with
  | skip => intro _;trivial
  | atom a =>
    intro i
    simp only [Script.code,Atom.code]
    split
    · cases a with
      | assignment b => cases b <;> trivial
      | _ => trivial
    · trivial
  | seq p q hp hq => exact hp.seq hq r
  | branch c p q hp hq => exact hp.branch hq c


abbrev Existing (op : Instruction R F L) := Allowed false op
abbrev Stable (P : Routine R F) := Effect false P
abbrev Growing (P : Routine R F) := Effect true P

theorem script_stable (C : Script R F) (r : Fin R) : Stable (C.code r) := script_effect false C r

theorem Effect.bank {P : Routine R F} (ok : Effect g P) (K : ℕ) : Effect g (P.bank K) := by
  intro i;have safe := ok i
  change Allowed g ((P.code i).registers (Fin.castAdd K))
  cases op : P.code i <;> simp_all [Instruction.registers,Allowed]

theorem Effect.map {P : Routine R F} (ok : Effect g P) (f : Fin R ↪ Fin S) : Effect g (RegisterMap.program P f) := by
  intro i;have safe := ok i
  change Allowed g ((P.code i).registers f)
  cases op : P.code i <;> simp_all [Instruction.registers,Allowed]

theorem Stable.runs {P : Routine R F} (ok : Stable P) (e : Extra K) {s t : Store R F} {k p}
    (run : P.Runs s t k p) : (routine P K).Runs (store e s) (store e t) k p := by
  have lift {a b : P.machine.State} {n c} (walk : Trace P.machine a b n c) :
      Trace (machine P.machine K) (state e a) (state e b) n c := by
    induction walk with
    | refl a => exact (Trace.refl (state e a)).weaken le_rfl (by change (heap e a.heap).keys.card≤_;rw [keys])
    | @step a b u n c taken _ ih =>
      have same : stepExtra a e=e := by
        have safe := ok a.pc
        cases op : P.code a.pc <;> simp_all [Allowed,stepExtra,Routine.machine]
      have ev := step e taken
      rw [same] at ev
      exact (Trace.step ev ih).weaken le_rfl (by change max (heap e a.heap).keys.card c≤_;rw [keys])
    | weaken _ ht hp ih => exact ih.weaken ht hp
  obtain ⟨j,halt,walk⟩ := run
  exact ⟨j,by simp [routine,halt,fields],lift walk⟩

end DCH.PointerMachine.RecordFields
