module

public import DCH.Merger.Machine.ScanPivotNativeForwardCall
import Mathlib.Tactic

/-! Dispatch either input on the caller's published locator with the same output ownership and precise cost. -/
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

namespace Zig.Forward
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}
open History

def program : Routine 10 9 := Init.dispatch merger

theorem step (session : Session D h s.heap dir l r A B I start)
    (slot : s.reg 0=.ptr i) (entry : Published s.heap dir l r A B I start p i)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (allowed : Allows I d p L) :
    ∃t C E loc,
      program.Runs s t (1239+377*L.length+391*(fresh_).length)
        (s.size+2*L.length+(fresh_).length) ∧
      Advance D h s t dir l r A B I start d p L C E loc ∧
      (∃reg es, Ready ⟨reg,s.heap⟩ I dir l r A B es ∧ OutputOwned s t dir l r A B es) := by
  obtain ⟨reg,es,ready,names⟩ := session.resident.1.expose
  have arg := names _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp legal.exposed)))
  obtain ⟨t,loc,go,out,frame⟩ := Init.dispatch_runs_owned (code:=merger)
    (cost:=1230+377*L.length+391*(fresh_).length) session.resident ready rfl slot
    (by rw [arg];exact entry.field) arg packet legal away
    (fun _ initial arg root pkt => runs initial arg root pkt legal away dis private_ allowed)
  obtain ⟨C,E,done_⟩ := History.advance session ready names out
  exact ⟨t,C,E,loc,go.mono (by omega) le_rfl,done_,⟨reg,es,ready,frame⟩⟩

def clock (e : Request) (I : Inputs) :=
  1239+377*e.packet.length+391*(e.output I).length

structure Invoked (D : Physical.Directory) (h : Storage) (dir l r : ℕ)
    (before : State) (e : Request) (after : State) (s t : Local) (i : ℕ) : Prop where
  old : before.Valid D h dir l r
  eligible : Accepted e D h before.input
  entry : Published before.heap dir l r before.a before.b before.input before.loc e.point i
  slot : s.reg 0=.ptr i
  packet : s.reg 1=e.head
  input : s.heap=before.heap
  allowed : Allows before.input e.side e.point e.packet
  issued : ∃reg es,Ready ⟨reg,s.heap⟩ before.input dir l r before.a before.b es ∧
    OutputOwned s t dir l r before.a before.b es
  execution : program.Runs s t (clock e before.input) (s.size+e.volume before.input)
  changed : Advance D h s t dir l r before.a before.b before.input before.loc e.side e.point e.packet after.a after.b after.loc
  output : t.heap=after.heap
  update : after.input=e.next before.input

variable {before after : State} {e : Request}

theorem invoke (old : before.Valid D h dir l r)
    (eligible : Accepted e D h before.input)
    (entry : Published before.heap dir l r before.a before.b before.input before.loc e.point i)
    (allowed : Allows before.input e.side e.point e.packet)
    (slot : s.reg 0=.ptr i) (head : s.reg 1=e.head) (heap : s.heap=before.heap) :
    ∃after t,Invoked D h dir l r before e after s t i := by
  have session : Session D h s.heap dir l r before.a before.b before.input before.loc := heap ▸ old
  obtain ⟨packet,private_⟩ := eligible.receive session
  obtain ⟨t,C,E,loc,run,out,issued⟩ := step session slot (heap ▸ entry) (head ▸ packet)
    eligible.edit eligible.away eligible.exclusive private_ allowed
  refine ⟨⟨t.heap,e.next before.input,C,E,loc⟩,t,old,eligible,entry,slot,head,heap,allowed,issued,?_,out,rfl,rfl⟩
  rw [Request.volume,←Nat.add_assoc]
  exact run

theorem Invoked.valid (call : Invoked D h dir l r before e after s t i) :
    after.Valid D h dir l r := by
  unfold State.Valid
  rw [←call.output,call.update]
  exact call.changed.next

theorem Invoked.survives (call : Invoked D h dir l r before e after s t i)
    {q : Point} {j : ℕ} (visible : q∈before.input.visible)
    (slot : Published before.heap dir l r before.a before.b before.input before.loc q j) :
    Published after.heap dir l r after.a after.b after.input after.loc q j ∧ after.loc q=before.loc q := by
  rw [←call.output,call.update]
  have mem := upperVertices_subset _ (mem_upperChain.mp visible)
  exact ⟨call.changed.preserves _ mem _ (call.input ▸ slot),call.changed.stable _ mem⟩


theorem Invoked.bound (call : Invoked D h dir l r before e after s t i) :
    program.Runs s t (1239*e.units before.input) (s.size+e.volume before.input) := by
  exact call.execution.mono (by rw [clock,Request.units];omega) le_rfl

end Zig.Forward

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
