module

public import DCH.Merger.Machine.ScanPivotNativeZigCharge
public import DCH.Merger.Machine.ScanPivotNativeForkSequence
import Mathlib.Tactic

/-! Invoke arbitrary-alternation Replace through the stable public slot ABI. The public program receives no side tag or search hint and restores the same resident session for subsequent calls. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig
open March
variable {x y z q : Point} {edge prior : Option Point} {P Q seen skipped : List Point} {t : Local}

open History

def program : Routine 10 9 := Init.dispatch algorithm

theorem step (session : Session D h s.heap dir l r A B I start)
    (slot : s.reg 0=.ptr i) (entry : Published s.heap dir l r A B I start p i)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃skipped t C E loc,Receipt I d p L skipped ∧
      program.Runs s t (466+37*L.length+351*(fresh_).length+300*skipped.length)
        (s.size+2*L.length+(fresh_).length) ∧
      Advance D h s t dir l r A B I start d p L C E loc := by
  obtain ⟨reg,es,ready,names⟩ := session.resident.1.expose
  have arg := names _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp legal.exposed)))
  obtain ⟨skip,path⟩ := receipt ready legal away dis
  obtain ⟨t,loc,go,out⟩ := Init.dispatch_runs (code:=algorithm)
    (cost:=457+37*L.length+351*(fresh_).length+300*skip.length) session.resident ready rfl slot
    (by rw [arg];exact entry.field) arg packet legal away
    (fun _ initial arg root pkt => runs_with initial arg root pkt legal away dis private_ path)
  obtain ⟨C,E,done_⟩ := History.advance session ready names out
  exact ⟨skip,t,C,E,loc,path,go.mono (by omega) le_rfl,done_⟩

def clock (e : Request) (I : Inputs) (skipped : List Point) :=
  466+37*e.packet.length+351*(e.output I).length+300*skipped.length

structure Accepted (e : Request) (D : Physical.Directory) (h : Storage) (I : Inputs) : Prop where
  packet : Packet D h e.packet e.head
  edit : LegalReplace I e.side e.point e.packet
  away : e.point∉I.side (!e.side)
  exclusive : BridgeCode.exclusive (e.next I)

theorem Accepted.receive {e : Request} (legal : Accepted e D h I)
    (session : Session D h k dir l r A B I start) :
    Packet D k e.packet e.head ∧ ∀q∈e.packet,D.base q∉[dir,l,r] := by
  obtain ⟨xs,entry,chain,pts,bases⟩ := legal.packet.contents
  refine ⟨⟨xs,entry,session.ext.chain chain,pts,bases⟩,?_⟩
  intro q hq
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (pts ▸ hq)
  obtain ⟨_,_,lk,_⟩ := SourceSplice.Chain.hasPayload chain hx
  rw [←bases _ hx]
  exact (session.private_ _ (Finmap.mem_of_lookup_eq_some lk)).header

structure Invoked (D : Physical.Directory) (h : Storage) (dir l r : ℕ)
    (before : State) (e : Request) (after : State) (s t : Local) (i : ℕ) (skipped : List Point) : Prop where
  old : before.Valid D h dir l r
  eligible : Accepted e D h before.input
  entry : Published before.heap dir l r before.a before.b before.input before.loc e.point i
  slot : s.reg 0=.ptr i
  packet : s.reg 1=e.head
  input : s.heap=before.heap
  receipt : Receipt before.input e.side e.point e.packet skipped
  execution : program.Runs s t (clock e before.input skipped) (s.size+e.volume before.input)
  changed : Advance D h s t dir l r before.a before.b before.input before.loc e.side e.point e.packet after.a after.b after.loc
  output : t.heap=after.heap
  update : after.input=e.next before.input

variable {before after : State} {e : Request}

theorem invoke (old : before.Valid D h dir l r)
    (eligible : Accepted e D h before.input)
    (entry : Published before.heap dir l r before.a before.b before.input before.loc e.point i)
    (slot : s.reg 0=.ptr i) (head : s.reg 1=e.head) (heap : s.heap=before.heap) :
    ∃after t skipped,Invoked D h dir l r before e after s t i skipped := by
  have session : Session D h s.heap dir l r before.a before.b before.input before.loc := heap ▸ old
  obtain ⟨packet,private_⟩ := eligible.receive session
  obtain ⟨skipped,t,C,E,loc,path,run,out⟩ := step session slot (heap ▸ entry) (head ▸ packet)
    eligible.edit eligible.away eligible.exclusive private_
  refine ⟨⟨t.heap,e.next before.input,C,E,loc⟩,t,skipped,old,eligible,entry,slot,head,heap,path,?_,out,rfl,rfl⟩
  rw [Request.volume,←Nat.add_assoc]
  exact run

theorem Invoked.valid (call : Invoked D h dir l r before e after s t i skipped) :
    after.Valid D h dir l r := by
  unfold State.Valid
  rw [←call.output,call.update]
  exact call.changed.next

theorem Invoked.survives (call : Invoked D h dir l r before e after s t i skipped)
    {q : Point} {j : ℕ} (visible : q∈before.input.visible)
    (slot : Published before.heap dir l r before.a before.b before.input before.loc q j) :
    Published after.heap dir l r after.a after.b after.input after.loc q j ∧ after.loc q=before.loc q := by
  rw [←call.output,call.update]
  have mem := upperVertices_subset _ (mem_upperChain.mp visible)
  exact ⟨call.changed.preserves _ mem _ (call.input ▸ slot),call.changed.stable _ mem⟩

end Zig

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
