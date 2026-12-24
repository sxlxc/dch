module

public import DCH.Hull.ChartSlotGroveIndexPacked
public import DCH.Hull.ChartSlotGroveIndexLayout
public import DCH.Hull.ChartSlotGroveLiftBank
import Mathlib.Tactic

/-! Run the indexed caller on the 37-register physical path and preserve the release stack. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}

open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

open SingletonEdit.Join (potential)


open Merger.Physical.SourceSplice (firstWord headAddr ptr)
open JoinDelete.Physical
variable {v : Layer hs ranks d p H} {src dst : ExtractorMove.Mem} {back : Word}

namespace Prepare.Operand.Index
open Upward (flag flag_runs live checked guard activation reports)
open PointerMachine.RecordFields
open JoinDelete.ReplyPath (Pending volume remaining balance credit reply)
variable {bad : List Point} {work : ℕ} {mid : ExtractorMove.Mem} {xs : List (Finset Point)}


theorem Route.add_frames {count : ℕ} {tail : Finset Point} {prev : Word}
    (stack : Stack hs ranks d p L K j z back T D i y prev tail count)
    (ready : Route hs ranks d p L H node x S K j z back T n)
    (layout : Layout H j) :
    Route hs ranks d p L H node x S D i y prev tail (n+count) := by
  induction stack generalizing n with
  | done => exact ready
  | push v top _ ih =>
    obtain ⟨old,below⟩ := layout.step (v:=v) ready.stack.enclosed
    rw [←Nat.add_assoc,Nat.add_right_comm]
    exact ih (.more v ready top old) below

theorem from_strike (res : Replaced hs ranks d p H node x n s t L e S)
    (layout : Layout H node) :
    Current hs ranks d p H node x S n e.scene.lines (caller t L) := by
  obtain ⟨a,out⟩ := res.run
  refine ⟨e.heap,e.scene.root,e.scene.x,?_,out.window rfl rfl rfl rfl,terminal out⟩
  have stack := res.trace.stack out
  change Route hs ranks d p L H node x S e.heap e.scene.root e.scene.x (t.reg 8) e.scene.lines n
  rw [res.parent]
  simpa only [Nat.zero_add] using Route.add_frames stack Route.done layout

def upCode : Descent.Program :=
  .seq 0 (loadCaller.code 0) (.seq 0 ((Lift.program finish).bank 19) (Upward.restore.code 0))

open SingletonEdit (small)
open Upward (output)

set_option maxRecDepth 4096 in
theorem upCode_runs (res : Replaced hs ranks d p H node x n s t L e S)
    (layout : Layout H node)
    (ok : Descent.Ready t L mate m frame) (closed : Lift.Closed L) :
    ∃u k J next xs work,upCode.Runs t u (7*work+99) u.size ∧
      Descent.Ready u J next k frame ∧ Kept L m mate J k next ∧ Lift.Closed J ∧
      Window d p S node (output u J) ∧ u.reg 8=.nil ∧ Hands t u ∧
      u.size+6*(packet S p).length=t.size+6*e.report.length+14*reports p xs ∧
      Exit hs ranks d p H node x S n e.scene.lines (caller t L) J xs work := by
  obtain ⟨init,initial,_⟩ := res.load ok closed
  obtain ⟨b,k,J,next,xs,work,run,post,kept,win,nil_,space_,trace⟩ := packed initial (from_strike res layout)
  let a := Store.extra (R:=18) (K:=19) (loadedCaller t)
  let u := b.extend a
  have bank := (Lift.program finish).bank_runs a run
  unfold small a at bank
  rw [Store.extend_base] at bank
  have ev : Upward.restore.exec u=some (Upward.restored u) := rfl
  have full_ := Routine.seq_runs 0 init (Routine.seq_runs 0 bank (Upward.restore.sound 0 ev).1)
  have time : Upward.restore.cost=12 := rfl
  have le : t.size≤b.size := run.input_size
  refine ⟨Upward.restored u,k,J,next,xs,work,full_.mono (by omega) ?_,
    ⟨post.data.union,post.data.disjoint,post.data.heap,post.data.release⟩,
    kept,post.ready.1,⟨win.header,win.stored⟩,nil_,?_,?_,trace⟩
  · change max t.size (max b.size b.size)≤b.size;omega
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · rw [e.reply];exact space_

end Prepare.Operand.Index

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
