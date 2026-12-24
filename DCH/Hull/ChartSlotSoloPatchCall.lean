module

public import DCH.Hull.ChartSlotSoloPatchPacked
import Mathlib.Tactic

/-! The parent consumes the raw packet in its own bank of registers, preserving the return path, the root occurrence and the rank schedule. -/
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

namespace Patch
open Merger.Physical.BridgeCode (ops)
variable {s : Descent.Machine} {d : JoinDelete.Physical.Directory} {slot node : ℕ}
  {m frame : Rows 6} {mate : ℕ → ℕ}
open Merger.Physical (head)
open Merger.Physical.SourceSplice (firstWord ptr headAddr)
open Merger.Physical.SharedHandle.Retained (read_live)
variable {pre post xs : List Cell}

abbrev small (s : Descent.Machine) : Lift.Host 10 := Store.base (K:=25) s

def setup : Descent.Fragment := ops [
  .assignment (.copy 3 15),.assignment (.copy 5 16),.assignment (.copy 8 17),
  .assignment (.copy 10 18),.assignment (.copy 11 19),.assignment (.copy 0 1),
  .assignment (.copy 2 0),.assignment (.copy 4 9),.assignment (.copy 25 11),
  .assignment (.clear 2),.assignment (.clear 3),.assignment (.clear 4),
  .assignment (.clear 5),.assignment (.clear 6),.assignment (.clear 7),
  .assignment (.clear 8)]

def putArgs (s : Descent.Machine) :=
  let a0 := (((s.put 15 (s.reg 3)).put 16 (s.reg 5)).put 17 (s.reg 8))
  let a3 := (((a0.put 18 (s.reg 10)).put 19 (s.reg 11)).put 1 (s.reg 0))
  let a6 := (((a3.put 0 (s.reg 2)).put 9 (s.reg 4)).put 11 (s.reg 25))
  let a9 := (((a6.put 2 .nil).put 3 .nil).put 4 .nil)
  let a12 := (((a9.put 5 .nil).put 6 .nil).put 7 .nil)
  (a12.put 8 .nil)

def restore : Descent.Fragment := ops [
  .assignment (.copy 11 25),.assignment (.copy 3 1),.assignment (.copy 6 2),
  .assignment (.copy 9 4),.assignment (.copy 15 3),.assignment (.copy 16 5),
  .assignment (.copy 17 8),.assignment (.copy 18 10),.assignment (.copy 19 11)]

def putBack (s : Descent.Machine) :=
  let a0 := (((s.put 25 (s.reg 11)).put 1 (s.reg 3)).put 2 (s.reg 6))
  let a3 := (((a0.put 4 (s.reg 9)).put 3 (s.reg 15)).put 5 (s.reg 16))
  (((a3.put 8 (s.reg 17)).put 10 (s.reg 18)).put 11 (s.reg 19))

def commit : Descent.Program :=
  .seq 0 (setup.code 0) (.seq 0 ((Lift.program program).bank 25) (restore.code 0))

set_option maxRecDepth 4096 in
theorem setup_runs (ok : Descent.Ready s H mate m frame) (closed : Lift.Closed H)
    (data : Counted H node (pre++x::post)) (chain : Merger.Physical.Chain H 1 xs)
    (arg : s.reg 2=.ptr x.addr) (header : s.reg 4=.ptr node) (packet : s.reg 0=head xs) :
    (setup.code 0).Runs s (putArgs s) 32 s.size ∧ Lift.Start (small (putArgs s)) m frame H mate ∧
    (small (putArgs s)).reg 0=.ptr x.addr ∧ (small (putArgs s)).reg 1=head xs ∧
    (small (putArgs s)).reg 9=.ptr node := by
  have ev : setup.exec s=some (putArgs s) := rfl
  refine ⟨(setup.sound 0 ev).1,⟨⟨closed,?_⟩,ok.heap,ok.dis,ok.release,ok.packed_,fun _ => rfl⟩,
    arg,packet,header⟩
  have nil_ : Lift.Live H .nil := by simp [Lift.Live]
  have old : Lift.Live H (s.reg 2) := by
    rw [arg];intro i eq;cases eq
    exact data.chain.cells.live _ (List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self))
  have root : Lift.Live H (s.reg 4) := by
    rw [header];intro i eq;cases eq;exact read_live data.count
  have fresh : Lift.Live H (s.reg 0) := by
    rw [packet]
    cases xs with
    | nil => exact nil_
    | cons c cs =>
      intro i eq;cases eq;exact chain.live _ (List.mem_map_of_mem List.mem_cons_self)
  intro i
  fin_cases i <;> first | exact nil_ | exact old | exact root | exact fresh

structure Sent (s t : Descent.Machine) (post xs : List Cell) : Prop where
  front : t.reg 0=firstWord xs (headAddr post)
  stop : t.reg 1=ptr (headAddr post)
  kept : ∀i : Fin 37,i∈[2,3,4,5,8,10,11,12,13,14,33,34,35,36] → t.reg i=s.reg i

set_option maxRecDepth 4096 in
theorem commit_runs (ok : Descent.Ready s H mate m frame) (closed : Lift.Closed H)
    (data : Counted H node (pre++x::post))
    (chain : Merger.Physical.Chain H 1 xs) (valid : ∀c∈xs,∃a,FingerTree.Code.read H c.addr 3=some (.ptr a))
    (apart : (xs.map Cell.addr).Disjoint (node::(pre++x::post).map Cell.addr))
    (arg : s.reg 2=.ptr x.addr) (header : s.reg 4=.ptr node) (packet : s.reg 0=head xs) :
    ∃t k K next,commit.Runs s t (168*xs.length+416) s.size ∧
      Descent.Ready t K next k frame ∧ Lift.Kept H m mate K k next ∧ Lift.Closed K ∧
      Installed H K node pre post xs x ∧ Sent s t post xs := by
  obtain ⟨init,begin_,slot_,head_,node_⟩ := setup_runs ok closed data chain arg header packet
  obtain ⟨u,k,K,next,walk,end_,keep,installed,first,stop,back,top⟩ :=
    packed begin_ data chain valid apart slot_ head_ node_
  let aux := Store.extra (R:=12) (K:=25) (putArgs s)
  let y := u.extend aux
  have bank := (Lift.program program).bank_runs aux walk
  unfold small aux at bank
  rw [Store.extend_base] at bank
  have ev : restore.exec y=some (putBack y) := rfl
  have total := Routine.seq_runs 0 init (Routine.seq_runs 0 bank (restore.sound 0 ev).1)
  have time : restore.cost=18 := rfl
  have space : y.size≤s.size := walk.output_size
  refine ⟨putBack y,k,K,next,total.mono (by omega) ?_,⟨end_.data.union,end_.data.disjoint,
    end_.data.heap,end_.data.release⟩,keep,end_.ready.1,installed,first,stop,?_⟩
  · change max s.size (max s.size y.size)≤_
    omega
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact back.trans arg.symm
  · rfl
  · exact top.trans header.symm
  all_goals rfl

end Patch

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
