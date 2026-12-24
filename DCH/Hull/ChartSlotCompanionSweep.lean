module

public import DCH.Hull.ChartSlotCompanionRestore
import Mathlib.Tactic

/-! Every payload is restored by a single pass over the affected records. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

variable {s u : Machine R} {reg : Fin R → Word} {p d : Fin R} {f : Fin 11}

theorem sweep_runs (ready : Ready H s.heap z (s.reg (head R)) xs)
    (zero : s.reg (null R)=.nil) (go : s.reg (copyTo R)=.nil) :
    ∃t,(sweep R).Runs s t (16*xs.length+5) s.size ∧ (∀i,t.reg (port i)=s.reg (port i)) ∧
      ∀i v,H.lookup i=some v → t.heap.lookup i=some (low v) := by
  induction xs generalizing s with
  | nil =>
    have hd : s.reg (head R)=.nil := by
      generalize eq : s.reg (head R)=w at *
      cases ready.stack;rfl
    let t := s.put (copyTo R) (.scalar 1)
    have one : (stop R).Runs s t 1 s.size := (Atom.sound (a:=.assignment (.constant 1 (copyTo R))) rfl).1
    have yes : (Comparison.equal (null R) (copyTo R)).target s=some true := by
      simp [Comparison.target,zero,go]
    have hit : (Comparison.equal (head R) (null R)).target s=some true := by
      simp [Comparison.target,zero,hd]
    have no : (Comparison.equal (null R) (copyTo R)).target t=some false := by
      simp [Comparison.target,t,Store.put,show null R≠copyTo R from apartRegs (by decide),zero]
    have test := Routine.branch_runs (Q:=(restore R).code (head R)) hit one
    have done_ : (sweep R).Runs t t 1 t.size := Routine.while_done no
    refine ⟨t,(Routine.while_step yes test done_).mono le_rfl (by simp [t,Store.size,Store.put]),
      fun i => by simp [t,Store.put,copyTo],?_⟩
    intro i v rd
    obtain pair|⟨_,_,_,_,false_⟩ := ready.at_ _ _ rd
    · exact pair.1
    · cases false_
  | cons c xs ih =>
    obtain ⟨i,b⟩ := c
    obtain ⟨v,w,hd,first,second,rest⟩ := ready.pop
    have ne : b≠i := by
      have ⟨a,c⟩ := ready.apart _ _ List.mem_cons_self
      exact fun e => c (e.symm ▸ a)
    let u := restored s i v w
    have one : ((restore R).code (head R)).Runs s u 12 s.size :=
      ((restore R).sound (head R) (restore_exec hd ne first second)).1
    have yes : (Comparison.equal (null R) (copyTo R)).target s=some true := by
      simp [Comparison.target,zero,go]
    have hit : (Comparison.equal (head R) (null R)).target s=some false := by
      simp [Comparison.target,zero,hd]
    have left : Ready H u.heap z (u.reg (head R)) xs := by simpa [u,restored] using rest
    have zero' : u.reg (null R)=.nil := by
      simpa [u,restored,show null R≠temp R from apartRegs (by decide),
        show null R≠spare R from apartRegs (by decide),show null R≠head R from apartRegs (by decide)] using zero
    have go' : u.reg (copyTo R)=.nil := by
      simpa [u,restored,show copyTo R≠temp R from apartRegs (by decide),
        show copyTo R≠spare R from apartRegs (by decide),show copyTo R≠head R from apartRegs (by decide)] using go
    obtain ⟨t,run,out,mem⟩ := ih left zero' go'
    have test := Routine.branch_runs (P:=stop R) hit one
    have sz := one.output_size
    refine ⟨t,(Routine.while_step yes test run).mono (by simp;omega) (by omega),?_,mem⟩
    intro i
    simpa [u,restored,head,temp,spare] using out i

theorem cleanup_runs (in_ : View H reg s z xs) :
    ∃t,(cleanup R).Runs s t (16*xs.length+7) s.size ∧ (∀i,t.reg (port i)=reg i) ∧
      ∀i v,H.lookup i=some v → t.heap.lookup i=some (low v) := by
  let u := s.put (copyTo R) .nil
  have clear : (Atom.assignment (.clear (copyTo R))).code.Runs s u 1 s.size :=
    (Atom.sound (a:=.assignment (.clear (copyTo R))) rfl).1
  have mid : View H reg u z xs := in_.work (j:=3) (by decide) (by decide) (by decide) .nil
  obtain ⟨t,run,ports,rows⟩ := sweep_runs mid.data.ready mid.zero (by simp [u,Store.put])
  exact ⟨t,(Routine.seq_runs (head R) clear run).mono (by omega) (by simp [u,Store.size,Store.put]),
    fun i => (ports i).trans (mid.ports i),rows⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
