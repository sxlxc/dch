module

public import DCH.Parametric.TicketTreeClosed
import Mathlib.Tactic

/-! Prepare the six-field machine directly from a null directory or from
the saved counters of an earlier call. Clear all other temporary registers. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


abbrev Full := Store (19+4) 6
abbrev Ops := Routine (19+4) 6

def low (s : Full) : Work := ⟨fun i => s.reg (Arena.port i),Arena.project s.heap⟩

def scratch : List (Fin 23) := [1,2,3,4,5,7,9,10,11,12,15,18,20,21,22]

def setup : Script 23 6 :=
  .branch (.equal 16 22)
    (ops [.assignment (.constant 0 8),.assignment (.constant 3 14),
          .assignment (.constant 0 16),.assignment (.constant 3 17)])
    (ops [.assignment (.copy 16 8),.assignment (.copy 17 14)])

def begin_ : Ops := .seq 0 ((ClearRegisters.code scratch).code 0) (setup.code 0)

def loaded (s : Full) (n : ℕ) : Full :=
  let x := (ClearRegisters.clean s scratch).put 8 (.scalar n)
  let y := x.put 14 (.scalar (Perturb.serialExponent 3 n))
  (y.put 16 (.scalar n)).put 17 (.scalar (Perturb.serialExponent 3 n))

def Numbers (s : Full) (n : ℕ) : Prop :=
  (n=0 ∧ s.reg 16=.nil ∧ s.reg 17=.nil) ∨
  (s.reg 16=.scalar n ∧ s.reg 17=.scalar (Perturb.serialExponent 3 n))

theorem begin_runs (s : Full) {n} (c : Numbers s n) :
    begin_.Runs s (loaded s n) 40 s.size := by
  let a := ClearRegisters.clean s scratch
  have nil_ : a.reg 22=.nil := by simp [a,ClearRegisters.clean,scratch]
  have id_ : a.reg 16=s.reg 16 := by simp [a,ClearRegisters.clean,scratch]
  have pow_ : a.reg 17=s.reg 17 := by simp [a,ClearRegisters.clean,scratch]
  have init : setup.exec a=some (loaded s n) := by
    rcases c with ⟨rfl,first,_⟩|⟨i,j⟩
    · change _=some ((((a.put 8 _).put 14 _).put 16 _).put 17 _)
      simp [setup,ops,Script.exec,Atom.exec,Assignment.eval,Comparison.target,id_,first,nil_,Perturb.serialExponent]
    · have r : a.reg 16=.scalar n := id_.trans i
      have v : a.reg 17=.scalar (Perturb.serialExponent 3 n) := pow_.trans j
      let b := (a.put 8 (.scalar n)).put 14 (.scalar (Perturb.serialExponent 3 n))
      have same : loaded s n=b := by
        have x : b.reg 16=.scalar n := r
        have y : b.reg 17=.scalar (Perturb.serialExponent 3 n) := v
        change (b.put 16 _).put 17 _=b
        rw [←x,←y]
        simp [Store.put,Function.update_eq_self]
      rw [same]
      simp [setup,ops,Script.exec,Atom.exec,Assignment.eval,Comparison.target,r,v,nil_,b,Store.put]
  have go := Routine.seq_runs 0 (ClearRegisters.runs s scratch 0) (setup.sound 0 init).1
  exact go.mono (by decide) (max_le le_rfl le_rfl)

theorem loaded_head (s : Full) (n : ℕ) :
    (loaded s n).reg (Arena.head 19)=s.reg (Arena.head 19) ∧
    (loaded s n).reg (Arena.null 19)=.nil := by
  change (loaded s n).reg 19=s.reg 19 ∧ (loaded s n).reg 22=.nil
  simp [loaded,Store.put,ClearRegisters.clean,scratch]

end DCH.Parametric.Outer.Catalog.TicketTree
