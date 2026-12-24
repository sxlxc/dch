module

public import DCH.Hull.ChartSlotSoloTopLayout
import Mathlib.Tactic

/-! Run the upper edit in the caller's actual register file and restore the rank, incidence and detachment registers upon return. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

namespace Upper
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}
open Merger.Physical (head)
open Merger.Physical.SourceSplice (HasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
variable {dir l r : ℕ} {pre post xs : List Cell}

open Merger.Physical.SourceSplice (ptr headAddr)
variable {L R : List Cell} {zs : List Promotion} {old child : ℕ}
  {m frame : Rows 6} {mate : ℕ → ℕ} {a : Descent.Machine}
  {before after_ : List Cell}

def boot : Descent.Fragment := ops [
  .assignment (.copy 3 18),.assignment (.copy 5 19),.assignment (.copy 8 20),
  .assignment (.copy 10 21),.assignment (.copy 11 22),.assignment (.copy 12 23),
  .assignment (.copy 13 24),.assignment (.copy 14 26),.assignment (.copy 25 17),
  .assignment (.clear 0),.assignment (.clear 3),.assignment (.clear 5),
  .assignment (.clear 6),.assignment (.clear 7),.assignment (.clear 8),
  .assignment (.clear 9),.assignment (.clear 10),.assignment (.clear 11),
  .assignment (.clear 12),.assignment (.clear 13),.assignment (.clear 14),
  .assignment (.clear 15)]

def prepare (s : Descent.Machine) :=
  let a0 := (((s.put 18 (s.reg 3)).put 19 (s.reg 5)).put 20 (s.reg 8))
  let a3 := (((a0.put 21 (s.reg 10)).put 22 (s.reg 11)).put 23 (s.reg 12))
  let a6 := (((a3.put 24 (s.reg 13)).put 26 (s.reg 14)).put 17 (s.reg 25))
  let a9 := (((a6.put 0 .nil).put 3 .nil).put 5 .nil)
  let a12 := (((a9.put 6 .nil).put 7 .nil).put 8 .nil)
  let a15 := (((a12.put 9 .nil).put 10 .nil).put 11 .nil)
  let a18 := (((a15.put 12 .nil).put 13 .nil).put 14 .nil)
  (a18.put 15 .nil)

def leave : Descent.Fragment := ops [
  .assignment (.copy 17 25),.assignment (.copy 18 3),.assignment (.copy 19 5),
  .assignment (.copy 20 8),.assignment (.copy 21 10),.assignment (.copy 22 11),
  .assignment (.copy 23 12),.assignment (.copy 24 13),.assignment (.copy 26 14)]

def reset (s : Descent.Machine) :=
  let a0 := (((s.put 25 (s.reg 17)).put 3 (s.reg 18)).put 5 (s.reg 19))
  let a3 := (((a0.put 8 (s.reg 20)).put 10 (s.reg 21)).put 11 (s.reg 22))
  (((a3.put 12 (s.reg 23)).put 13 (s.reg 24)).put 14 (s.reg 26))

def invoke : Descent.Program :=
  .seq 0 (boot.code 0) (.seq 0 (upper.bank 19) (leave.code 0))

set_option maxRecDepth 4096 in
theorem boot_runs (ready : Descent.Ready a H mate m frame) (closed : Lift.Closed H)
    (src : Interval H old child before after_ xs)
    (linked : Thread H child (before++xs++after_))
    (arg : a.reg 2=.ptr old) (right : a.reg 1=ptr (headAddr after_)) (head_ : a.reg 4=.ptr child) :
    (boot.code 0).Runs a (prepare a) 44 a.size ∧
    Lift.Start (small (prepare a)) m frame H mate ∧
    (small (prepare a)).reg 2=.ptr old ∧ (small (prepare a)).reg 1=ptr (headAddr after_) ∧
      (small (prepare a)).reg 4=.ptr child := by
  have ev : boot.exec a=some (prepare a) := rfl
  refine ⟨(boot.sound 0 ev).1,⟨⟨closed,?_⟩,ready.heap,ready.dis,ready.release,ready.packed_,fun _ => rfl⟩,
    arg,right,head_⟩
  have nil_ : Lift.Live H .nil := by simp [Lift.Live]
  have left : Lift.Live H (a.reg 2) := by
    rw [arg];intro i eq;cases eq;exact read_live src.before
  have root : Lift.Live H (a.reg 4) := by
    rw [head_];intro i eq;cases eq;exact read_live linked.forward.1
  have end_ : Lift.Live H (a.reg 1) := by
    rw [right]
    cases after_ with
    | nil => exact nil_
    | cons z rest =>
      intro i eq;cases eq;exact read_live src.after_
  intro i
  fin_cases i <;> first | exact nil_ | exact left | exact root | exact end_

structure Returned (a b : Descent.Machine) (node slot : ℕ) (post : List Cell) (zs : List Promotion) : Prop where
  front : b.reg 0=Merger.Physical.SourceSplice.firstWord (above zs) (headAddr post)
  stop : b.reg 1=ptr (headAddr post)
  old : b.reg 2=.ptr slot
  parent : b.reg 4=.ptr node
  saved : ∀i : Fin 37,i∈[3,5,8,10,11,12,13,14,33,34,35,36] → b.reg i=a.reg i

set_option maxRecDepth 4096 in
theorem invoke_runs (ready : Descent.Ready a H mate m frame) (closed : Lift.Closed H)
    (src : Interval H old child before after_ xs) (linked : Thread H child (before++xs++after_))
    (site : Site H old node x.addr dir l y.addr) (data : Original H node l pre post L R x y)
    (arg : a.reg 2=.ptr old) (right : a.reg 1=ptr (headAddr after_)) (head_ : a.reg 4=.ptr child) :
    ∃b k J K M next zs,invoke.Runs a b (679*xs.length+1157) (a.size+6*xs.length) ∧
      Descent.Ready b M next k frame ∧ Lift.Kept H m mate M k next ∧ Lift.Closed M ∧
      Passed H J K M node dir l pre post L R x y xs zs ∧ Returned a b node x.addr post zs := by
  obtain ⟨first,start_,arg_,right_,head__⟩ := boot_runs ready closed src linked arg right head_
  obtain ⟨u,k,J,K,M,next,ys,run,end_,keep,post_,ports⟩ := upper_runs start_ src site data arg_ right_ head__
  let aux := Store.extra (R:=18) (K:=19) (prepare a)
  let v := u.extend aux
  have bank := upper.bank_runs aux run
  unfold small aux at bank
  rw [Store.extend_base] at bank
  have ev : leave.exec v=some (reset v) := rfl
  have full := Routine.seq_runs 0 first (Routine.seq_runs 0 bank (leave.sound 0 ev).1)
  have time : leave.cost=18 := rfl
  have space : v.size≤a.size+6*xs.length := run.output_size
  refine ⟨reset v,k,J,K,M,next,ys,full.mono (by omega) ?_,
    ⟨end_.data.union,end_.data.disjoint,end_.data.heap,end_.data.release⟩,
    keep,end_.ready.1,post_,ports.front,ports.stop,ports.old,ports.parent,?_⟩
  · change max a.size (max (a.size+6*xs.length) v.size)≤_
    omega
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Upper

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
