module

public import DCH.Hull.ChartBucketCarrySplit
import Mathlib.Tactic

/-! Finite control for all higher pages. Two extra registers preserve
the return cursor and degree while the native page workers run.
A singleton returns a null right descriptor. A split resumes only
when there is a further page. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open PageEditMachine (Ref Kept)
open NavigationBuildMachine (Bounds)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open NavigationRepairFocus (prior following)
open NavigationPublishSplit (available Published)
open BucketMemory.Native.Historical (Preserves)
open scoped Classical

open Merger.Physical.BridgeCode (Script Atom ops set assign)
abbrev State := PointerMachine.Store (63+2) 6
abbrev Code := Script (63+2) 6
abbrev Program := Routine (63+2) 6

def high (w z : Word) : Fin 2 → Word := ![w,z]
def pack (s : Split.Log.Mem) (w z : Word) : State := s.extend (high w z)
theorem low (s : Split.Log.Mem) (w z : Word) (i : Fin 63) :
    (pack s w z).reg (Fin.castAdd 2 i)=s.reg i := by simp only [pack,Store.extend,Fin.addCases_left]
theorem hi (s : Split.Log.Mem) (w z : Word) :
    (pack s w z).reg 63=w ∧ (pack s w z).reg 64=z := by
  change (pack s w z).reg (Fin.natAdd 63 0)=w ∧ (pack s w z).reg (Fin.natAdd 63 1)=z
  simp only [pack,Store.extend,Fin.addCases_right];exact ⟨rfl,rfl⟩

def save : Code := ops [.assignment (.copy 28 63),.assignment (.copy 26 64)]
def decision : Comparison (63+2) := .less 41 40
def restore : Code := ops [.assignment (.copy 63 28),.assignment (.copy 64 26),.assignment (.clear 63)]
def stop : Code := ops [.read 45 3 1,.assignment (.clear 2)]
def again : Code := .branch (.equal 28 63) .skip (assign (.clear 64))
def resume : Code := .seq restore again
def finish : Code := .seq restore stop
def more : Program := .seq 62 (Split.Log.overflow.bank 2) (resume.code 62)
def halt : Program := .seq 62 (fit.bank 2) (finish.code 62)
def branch : Program := .branch decision more halt
def saved : Program := .seq 62 (save.code 62) branch
def body : Program := .seq 62 ((adjust.code 62).bank 2) saved
def test : Comparison (63+2) := .equal 63 64
def loop := Routine.repeatWhile test 62 body

theorem save_exec (s : Split.Log.Mem) (e) :
    save.exec (s.extend e)=some (pack s (s.reg 28) (s.reg 26)) := by
  have a : (s.extend e).reg 28=s.reg 28 := by
    change (s.extend e).reg (Fin.castAdd 2 28)=_;simp only [Store.extend,Fin.addCases_left]
  simp only [save,ops,Script.exec,Option.bind_some,Atom.exec,Assignment.eval,a,Store.put,
    Option.some.injEq]
  refine congrArg₂ PointerMachine.Store.mk ?_ rfl
  funext j
  refine Fin.addCases (m:=63) (n:=2) ?_ ?_ j
  · intro i
    have x : Fin.castAdd 2 i≠63 := by intro h;have := congrArg Fin.val h;change i.val=63 at this;omega
    have y : Fin.castAdd 2 i≠64 := by intro h;have := congrArg Fin.val h;change i.val=64 at this;omega
    simp only [Function.update_of_ne x,Function.update_of_ne y,Store.extend,Fin.addCases_left]
  · intro i
    fin_cases i <;> rfl

def back (s : State) (tail : Word) (g : ℕ) :=
  ((s.put 28 tail).put 26 (.scalar (g:ℝ))).put 63 .nil

theorem restore_exec (t : Split.Log.Mem) (w : Word) (g : ℕ) :
    restore.exec (pack t w (.scalar (g:ℝ)))=some (back (pack t w (.scalar (g:ℝ))) w g) := by
  simp [restore,ops,Script.exec,Atom.exec,Assignment.eval,back,Store.put,(hi _ _ _).1,(hi _ _ _).2]

structure Restored (s : Split.Log.Mem) (t : State) (tail : Word) (g : ℕ) : Prop where
  heap : t.heap=s.heap
  path : t.reg 28=tail
  degree : t.reg 26=.scalar (g:ℝ)
  log : t.reg 57=s.reg 57
  page : t.reg 45=s.reg 45

theorem resume_runs (t : Split.Log.Mem) (w : Word) (g : ℕ) :
    ∃u,(resume.code 62).Runs (pack t w (.scalar (g:ℝ))) u 12 t.size ∧
      Restored t u w g ∧ u.reg 1=t.reg 1 ∧ u.reg 2=t.reg 2 ∧
      test.target u=some (decide (w≠.nil)) := by
  let s := pack t w (.scalar (g:ℝ))
  let v := back s w g
  let u := if w=.nil then v else v.put 64 .nil
  have arg : (Comparison.equal 28 63).target v=some (decide (w=.nil)) := by
    simp [v,back,Store.put,Comparison.target]
  have exec : resume.exec s=some u := by
    change (restore.exec (pack t w (.scalar (g:ℝ)))).bind again.exec=_
    rw [restore_exec,Option.bind_some]
    change again.exec v=_
    by_cases eq : w=.nil <;> simp [again,Script.exec,arg,eq,u,assign,Atom.exec,Assignment.eval]
  have a : s.reg 57=t.reg 57 := low t _ _ 57
  have b : s.reg 45=t.reg 45 := low t _ _ 45
  have c : s.reg 1=t.reg 1 := low t _ _ 1
  have d : s.reg 2=t.reg 2 := low t _ _ 2
  have e : s.reg 64=.scalar (g:ℝ) := (hi _ _ _).2
  refine ⟨u,(resume.sound 62 exec).1.mono (by decide) le_rfl,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals by_cases eq : w=.nil <;> simp [u,v,eq,back,Store.put,test,Comparison.target,a,b,c,d,e]
  all_goals rfl

theorem finish_runs (t : Split.Log.Mem) (w : Word) (g : ℕ) {r d}
    (ptr : t.reg 45=.ptr r) (rd : HierarchySeekMachine.Held (Arena.project t.heap) r 3 (.ptr d)) :
    ∃u,(finish.code 62).Runs (pack t w (.scalar (g:ℝ))) u 12 t.size ∧
      Restored t u w g ∧ u.reg 1=.ptr d ∧ u.reg 2=.nil ∧ test.target u=some false := by
  obtain ⟨row,hit,desc⟩ := Split.Log.field rd
  have edge : row 3=.ptr d := desc
  let s := pack t w (.scalar (g:ℝ))
  let v := back s w g
  let u := (v.put 1 (.ptr d)).put 2 .nil
  have a : s.reg 57=t.reg 57 := low t _ _ 57
  have b : s.reg 45=t.reg 45 := low t _ _ 45
  have e : s.reg 64=.scalar (g:ℝ) := (hi _ _ _).2
  have exec : finish.exec s=some u := by
    have v45 : v.reg 45=.ptr r := by simp [v,back,Store.put,b,ptr]
    have lookup : v.heap.lookup r=some row := hit
    change (restore.exec (pack t w (.scalar (g:ℝ)))).bind stop.exec=_
    rw [restore_exec,Option.bind_some]
    change stop.exec v=_
    simp [stop,ops,Script.exec,Atom.exec,Assignment.eval,u,v45,lookup,edge]
  refine ⟨u,(finish.sound 62 exec).1.mono (by decide) le_rfl,⟨rfl,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp [u,v,back,Store.put,test,Comparison.target,a,b,e]

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
