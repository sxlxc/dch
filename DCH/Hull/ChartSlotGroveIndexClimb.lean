module

public import DCH.Hull.ChartSlotGroveIndexRetain
import Mathlib.Tactic

/-! One indexed upward step, starting at the actual child window and ending with a renewed interval. Neither source hull is scanned. -/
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


theorem relay_args (pending : Dormant v s.heap w) (curr : s.reg 8=.ptr v.y.addr)
    (win : Window d p v.chosen.lines v.nodeOf s)
    (active : Preserved s.heap v.nodeOf (pair v.leftCells v.rightCells v.side) p) (old : Old v) :
    ∃Y t,Thread s.heap v.nodeOf Y ∧
      relay.Runs s (t.put 15 (s.reg 0)) (8*(input_).length+32) (s.size+(input_).length) ∧
      PacketCopy.FreshPacket d s.heap t.heap input_ (t.reg 1) ∧
      Packet d t.heap input_ (t.reg 1) ∧ Extends s.heap t.heap ∧
      Passed t v.y.addr v.x.addr v.child w (head v.pair.fork.lower) ∧
      Dormant v t.heap w ∧ Fresh v t (Left v Y) (Right v Y) (s.reg 0) := by
  obtain ⟨pre,X,post,th,pts,bases,first,right⟩ := win.rows
  obtain ⟨t,run,fresh,call,more,ready⟩ :=
    relay_runs th first right win.header bases curr pending.forward
  rw [pts] at fresh call
  have len := congrArg List.length pts
  rw [List.length_map] at len
  rw [len] at run
  have parent : Dormant v t.heap w := by
    apply pending.grow
    intro i hi
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp hi
    exact (more _ _ rd).trans rd.symm
  have sub : X⊆pre++X++post :=
    fun _ hx => List.mem_append_left _ (List.mem_append_right _ hx)
  refine ⟨_,t,th,run,fresh,call,more,ready,parent,
    survive parent active th old,X,ptr (headAddr post),pts,?_,?_,?_,?_⟩
  · cases h : v.side <;> simp [Left,Right,pair,h]
  · rw [first,←nextAt_head]
  · exact Merger.Physical.SourceSplice.Extends.links more (ReturnLinks.thread_bounds th).1
  intro x hx
  exact Merger.Physical.SourceSplice.Chain.hasPayload (th.extend more).cells (sub hx)

def climb : Routine 16 9 := .seq 0 relay program

def charge (v : Layer hs ranks d p H) (skipped : List Point) :=
  stepCost v skipped+19*(packet v.chosen.lines p).length+36*(packet v.lines p).length+76

structure Went (v : Layer hs ranks d p H) (w : Word) (s c : Store 16 9)
    (skip : List Point) : Prop where
  receipt : Receipt v.before v.side p (packet v.chosen.lines p) skip
  window : Window d p v.lines v.root c
  parent : c.reg 8=w
  survivors : Preserved c.heap v.root v.pair.fork.upper p
  size : c.size=s.size+3*(packet v.chosen.lines p).length+4*(packet v.lines p).length
  caches : ∃Y t,Thread s.heap v.nodeOf Y ∧
    PacketCopy.FreshPacket d s.heap t.heap (packet v.chosen.lines p) (t.reg 1) ∧
    Extends s.heap t.heap ∧
    RepairedCaches v w t c skip (Left v Y) (Right v Y)
  record : ∃Y t,Thread s.heap v.nodeOf Y ∧
    PacketCopy.FreshPacket d s.heap t.heap (packet v.chosen.lines p) (t.reg 1) ∧
    Extends s.heap t.heap ∧ Complete v w t c skip (Left v Y) (Right v Y)

theorem climb_runs (pending : Dormant v s.heap w) (curr : s.reg 8=.ptr v.y.addr)
    (win : Window d p v.chosen.lines v.nodeOf s)
    (active : Preserved s.heap v.nodeOf (pair v.leftCells v.rightCells v.side) p) (old : Old v) :
    ∃skip c,climb.Runs s c (charge v skip) c.size ∧ Went v w s c skip := by
  obtain ⟨Y,t,thread,go,fresh,pkt,more,arg,parent,feed⟩ := relay_args pending curr win active old
  obtain ⟨skip,c,run,done_,after_⟩ := program_runs parent arg pkt feed
  have sz : t.size=s.size+(input_).length := by
    obtain ⟨cells,alloc,_,_,points,_⟩ := fresh
    have len : cells.length=(input_).length := by rw [←points,List.length_map]
    simpa only [Store.size,List.length_map,len] using alloc.size
  have room := done_.repaired.size
  refine ⟨skip,c,(Routine.seq_runs 0 go run).mono (by unfold charge;omega) (by omega),
    done_.repaired.receipt,done_.repaired.window,done_.repaired.parent,
    retained done_,?_,⟨Y,t,thread,fresh,more,after_⟩,Y,t,thread,fresh,more,done_⟩
  unfold volume at room
  omega

theorem climb_growing : RecordFields.Growing climb := relay_growing.seq program_growing _

end Index
end Operand
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
