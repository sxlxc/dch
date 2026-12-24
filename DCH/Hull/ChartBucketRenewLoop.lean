module

public import DCH.Hull.ChartBucketRenewKeys
import Mathlib.Tactic

/-! Traverse the native linked list of report cells. Each iteration
reads the next pointer only after both calls have returned, and
charges the two searches and their cleanup to the key pass. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Renew
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys hiding Report
open Sentinels.Symbolic (Leaf Report endpoints)
open BucketMemory.Native.Historical (Preserves SideAt)
open Merger.Physical.BridgeCode (Script Atom ops)
open Seek Seek.Up
open scoped Classical


open Merger.Physical.BridgeCode (assign)

def mark : Code := .branch (.equal (high 4) (high 5))
  (assign (.constant 1 (high 6))) (assign (.clear (high 6)))
def marked (s : Mem) := s.put (high 6) (ResidentCommands.marker (s.reg (high 4)))
def begin_ : Code := .seq (ops [.assignment (.copy (high 0) (high 4)),.assignment (.clear (high 5))]) mark
def advance : Code := .seq (.atom (.read (high 4) 0 (high 4))) mark
def test := Comparison.equal (high 6) (high 5)
def body : Prog := .seq (high 6) pair (advance.code (high 6))
def loop := Routine.repeatWhile test (high 6) body
def keysProgram := Routine.seq (high 6) (begin_.code (high 6)) loop

structure Cursor (c : Config) (side cur : Word) (s : Mem) : Prop where
  root : s.reg (high 1)=c.root
  nav : s.reg (high 2)=side
  current : s.reg (high 4)=cur
  zero : s.reg (high 5)=.nil
  flag : s.reg (high 6)=ResidentCommands.marker cur

structure Same (s t : Mem) : Prop where
  heap : t.heap=s.heap
  kept : ∀j : Fin 7,j≤3 → t.reg (high j)=s.reg (high j)

theorem mark_exec (s : Mem) (zero : s.reg (high 5)=.nil) : mark.exec s=some (marked s) := by
  by_cases hit : s.reg (high 4)=.nil <;>
    simp [mark,marked,Script.exec,assign,Atom.exec,Assignment.eval,Comparison.target,zero,
      ResidentCommands.marker,hit]

theorem init (s : Mem) {c : Config} (atNode : s.reg (high 1)=c.root) :
    ∃u,(begin_.code (high 6)).Runs s u 7 s.size ∧ Same s u ∧
      Cursor c (s.reg (high 2)) (s.reg (high 0)) u := by
  let v := (s.put (high 4) (s.reg (high 0))).put (high 5) .nil
  have exec : begin_.exec s=some (marked v) := by
    change mark.exec v=_
    exact mark_exec v (by simp [v,Store.put])
  refine ⟨_,(begin_.sound (high 6) exec).1,⟨rfl,?_⟩,?_⟩
  · intro j hj
    simp [marked,v,Store.put,show j≠4 by omega,show j≠5 by omega,show j≠6 by omega]
  · constructor <;> simp [marked,v,Store.put,atNode]

variable {c : Config} {idx : Epoch} {fb : Row} {q : Rows 6} {k i N M : ℕ}
    {t : Sentinels.Symbolic.Tree (k+1)} {m : Fleet} {side cur : Word} {rs : List Report} {r : Report}
    {ticket : Point→ℕ} {row : Batch.Cell}

theorem advance_runs {s v : Mem} (before : Cursor c side (.ptr i) s) (rd : s.heap.lookup i=some row)
    (heap : v.heap=s.heap) (saved : ∀j,v.reg (high j)=s.reg (high j)) :
    ∃u,(advance.code (high 6)).Runs v u 5 v.size ∧ Same s u ∧ Cursor c side (row 0) u := by
  let z := v.put (high 4) (row 0)
  have exec : advance.exec v=some (marked z) := by
    have load : (Atom.read (high 4) 0 (high 4) : Atom width 6).exec v=some z := by
      simp [Atom.exec,saved,before.current,heap,rd,z,Store.put]
    simp only [advance,Script.exec,load,Option.bind_some]
    exact mark_exec z (by simp [z,Store.put,saved,before.zero])
  refine ⟨marked z,(advance.sound (high 6) exec).1.mono (by decide) le_rfl,⟨heap,?_⟩,?_⟩
  · intro j hj
    simp [marked,z,Store.put,show j≠4 by omega,show j≠6 by omega,saved]
  · constructor <;> simp [marked,z,Store.put,saved,before.root,before.nav,before.zero]

theorem loop_runs (limit : PageKeyMachine.clock=N) (compareTime : NavigationCompare.clock=M)
    (s : Mem) (old : Archive c s.heap m idx q fb) (ready : Stream.Stable c s.heap m idx fb side)
    (cursor : Cursor c side cur s) (input : Stream.Input c q fb ticket cur rs) (ok : Available c idx rs) :
    ∃dst,loop.Runs s dst (work N M c idx rs) (s.size+peak c idx rs) ∧ Same s dst := by
  induction rs generalizing idx s cur with
  | nil =>
    have done : test.target s=some false := by
      have empty : cur=.nil := input
      simp [test,Comparison.target,cursor.zero,cursor.flag,empty,ResidentCommands.marker]
    have least : 1≤work N M c idx [] := by
      change 1≤rate N M*1
      unfold rate;omega
    exact ⟨s,(Routine.while_done done).mono least (Nat.le_add_right ..),rfl,fun _ _ => rfl⟩
  | cons r rs ih =>
    obtain ⟨k,t,root,cached,ok⟩ := ok.resolve_left (by simp)
    obtain ⟨i,row,rfl,rd,both,_,rest⟩ := input
    have yes : test.target s=some true := by
      simp [test,Comparison.target,cursor.zero,cursor.flag,ResidentCommands.marker]
    have stored : Stream.Stable c s.heap m idx fb (s.reg (high 2)) := cursor.nav ▸ ready
    obtain ⟨v,first,heap,reg⟩ := pair_runs limit compareTime s old stored root cached cursor.current rd both
      cursor.root ok.cons.1 ok.cons.2.1
    obtain ⟨u,last,same,back⟩ := advance_runs cursor (old.reads _ _ rd) heap reg
    have now_ : Archive c u.heap m (next idx) q fb := same.heap.symm ▸ First.reserve_ok (First.reserve_ok old)
    have nav : Stream.Stable c u.heap m (next idx) fb side := same.heap.symm ▸ stable_reserve (stable_reserve ready)
    obtain ⟨dst,tail,finish⟩ := ih u now_ nav back rest (.inr ⟨k,t,root,cached,ok.cons.2.2⟩)
    have step := Routine.seq_runs (high 6) first last
    have whole := Routine.while_step yes step tail
    obtain ⟨time,space,sub⟩ := step_charge N M root cached ok
    have a : v.size=s.size := congrArg (fun h => h.keys.card) heap
    have b : u.size=s.size := congrArg (fun h => h.keys.card) same.heap
    exact ⟨dst,whole.mono (by omega) (by omega),finish.heap.trans same.heap,
      fun j hj => (finish.kept _ hj).trans (same.kept _ hj)⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Renew
