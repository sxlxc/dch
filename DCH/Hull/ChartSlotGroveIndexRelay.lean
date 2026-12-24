module

public import DCH.Hull.ChartSlotGroveIndexFull
import Mathlib.Tactic

/-! Carry the real first public pointer across the reply copier in register fifteen. -/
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
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

open SingletonEdit (Counted)
open SingletonEdit.Upper (scope)
open SingletonEdit.Patch (Installed)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload firstWord ptr headAddr)
open Merger.Physical.SharedHandle (base_copy)

variable {pre post Xs Ys : List Merger.Physical.Cell} {ls : List Point}

open Merger.Physical.BridgeCode (Script Atom ops)
variable {Y E F : List Merger.Physical.Cell}


namespace Operand
open Merger.Physical.SourceSplice (setField set_keys set_read Links nextAt nextAt_head links_append lastWord_head)
open Wire (marked Scanned marked_read)
open Merger.Physical.SharedHandle.Retained (read_live)

variable {c : Store 16 9} {lo hi : Word}




open JoinDelete.Physical
open JoinDelete.Physical.ForkPath.Borrowed
open JoinDelete (inputsAt)
open Merger.Physical (Base)


local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)

namespace Index

open Merger.Physical.SharedHandle (Owners)
open Merger.Physical.SharedHandle.Creation (Ready)
open Merger.Physical.SharedHandle.Alignment (Item)
open Merger.Physical.BridgeCode (assign)
open Wire (Fixed Begun Scanned)
variable {m : FingerTree.Code.Memory} {I : Merger.Inputs} {entries : List Merger.Physical.SharedHandle.Alignment.Item}
    {P Q : List Vertex}

open Merger.Physical.SourceSplice (Extends.links Extends.read)
open Merger.Physical.BridgeCode (assign)
variable {first : Word}

def save : Script 16 9 := assign (.copy 0 15)

def forward : Script 16 9 := ops [.assignment (.copy 0 1),.assignment (.copy 12 0),
  .read 12 4 13,.read 13 4 14,.read 12 2 6,.read 6 1 2]

def relay : Routine 16 9 :=
  .seq 0 (save.code 0) (.seq 0 ReplyCopy.program (forward.code 0))

theorem forward_runs (parent : ReplyCopy.Parent s.heap i j child w lo) (curr : s.reg 12=.ptr i) :
    ∃t,(forward.code 0).Runs s (t.put 15 (s.reg 15)) 12 s.size ∧ t.heap=s.heap ∧
       t.reg 1=s.reg 0 ∧ Passed t i j child w lo := by
  obtain ⟨a,ra,head⟩ := FingerTree.Code.fetch parent.header
  obtain ⟨b,rb,one⟩ := FingerTree.Code.fetch parent.first
  obtain ⟨c,rc,jump⟩ := FingerTree.Code.fetch parent.up
  obtain ⟨z,rz,after⟩ := FingerTree.Code.fetch parent.back
  cases Option.some.inj (ra.symm.trans rc)
  let t := (((((s.put 1 (s.reg 0)).put 0 (.ptr i)).put 13 (.ptr j)).put 14 w).put 6
    (.ptr child)).put 2 lo
  have ev : forward.exec s=some t := by
    simp [forward,ops,Script.exec,Atom.exec,Assignment.eval,t,Store.put,curr,ra,rb,rz,
      head,one,jump,after,Function.update]
  let u := t.put 15 (.ptr child)
  have restore : u.put 15 (s.reg 15)=t := by
    change u.put 15 (t.reg 15)=t
    simp [u,Store.put]
  exact ⟨u,restore.symm ▸ (forward.sound 0 ev).1,rfl,rfl,rfl,rfl,curr,rfl,rfl,rfl⟩

theorem relay_runs (th : Thread s.heap node (A++X++B))
    (first : s.reg 0=firstWord X (headAddr B)) (right : s.reg 1=ptr (headAddr B))
    (root : s.reg 4=.ptr node) (bases : ∀c∈X,c.base=d.base c.point)
    (back : s.reg 8=.ptr i) (parent : ReplyCopy.Parent s.heap i j child w lo) :
    ∃t,relay.Runs s (t.put 15 (s.reg 0)) (8*X.length+32) (s.size+X.length) ∧
      PacketCopy.FreshPacket d s.heap t.heap (X.map Merger.Physical.Cell.point) (t.reg 1) ∧
      Packet d t.heap (X.map Merger.Physical.Cell.point) (t.reg 1) ∧
      Extends s.heap t.heap ∧ Passed t i j child w lo := by
  let u := s.put 15 (s.reg 0)
  have saved : save.exec s=some u := rfl
  obtain ⟨a,copy,fresh,packet,more,cur,keep⟩ :=
    ReplyCopy.program_runs u th first right root bases
  obtain ⟨t,run,heap,pt,done_⟩ := forward_runs (parent.extend more) (cur.trans back)
  have init := (save.sound 0 saved).1
  have size : a.size≤s.size+X.length := copy.output_size
  have arg : a.reg 15=s.reg 0 := keep 15 (by decide)
  rw [arg] at run
  refine ⟨_,(Routine.seq_runs 0 init (Routine.seq_runs 0 copy run)).mono ?_ ?_,?_,?_,?_,done_⟩
  · rw [show save.cost=1 from rfl];omega
  · change max s.size (max (s.size+X.length) a.size)≤_
    omega
  · rw [pt,heap];exact fresh
  · rw [pt,heap];exact packet
  · rw [heap];exact more

theorem relay_growing : RecordFields.Growing relay := by
  open RecordFields in
    have program : Growing ReplyCopy.program :=
      (script_effect true _ _).seq (Lift.checked_packet.bank 6) _
    exact (script_effect true _ _).seq (program.seq (script_effect true _ _) _) _

end Index
end Operand
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
