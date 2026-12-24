module

public import DCH.Merger.Machine.ScanPivotNativeDuoCall
import Mathlib.Tactic

/-! Recover the edited side from the published slot, switch programs and prove the result for the same authenticated call. -/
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

namespace Zig.Duo
open March Memo Trim Glide Region Anchor Relay
open Shield (Shelter Test)
open Peel (Tracked Span Allowed stock)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}
open History

def program (g : Bool) : Routine 14 9 := .seq 0 ((Init.openSlot.code 0).bank 4)
  (.branch (.equal 2 3) (merger g true) (merger g false))

theorem step (session : Session D h s.heap dir l r A B I start) (tracked : Tracked I g b u wallet) (law : Law I f)
    (table : Table s.heap I start f)
    (slot : s.reg 0=.ptr i) (entry : Published s.heap dir l r A B I start p i)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (perm : Permitted I g b u d p L) :
    ∃F new_ v k t C E loc,
      (program g).Runs (Relay.enter s start wallet) (Relay.enter t loc new_) (4210+537*L.length+551*(fresh_).length+180*k)
        (s.size+2*L.length+(fresh_).length) ∧
      Advance D h s t dir l r A B I start d p L C E loc ∧
      Law target_ F ∧ Table t.heap target_ loc F ∧ Tracked target_ g b v new_ ∧
      180*k+stock target_ g v new_≤stock I g u wallet+180+180*L.length := by
  obtain ⟨reg,es,ready,names⟩ := session.resident.1.expose
  have arg := names _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp legal.exposed)))
  obtain ⟨c,open_,heap,handle,pkt,root,test⟩ := Init.openSlot_exec (s:=s) ready rfl slot
    (by rw [arg];exact entry.field) legal away
  obtain ⟨F,new_,v,k,t,es',loc,body,⟨r',old⟩,out,_,next⟩ :=
    runs (s:=c) (heap ▸ session.resident) tracked law (heap ▸ table) (arg ▸ handle) root
      (by rw [pkt,heap];exact packet) legal away dis private_ perm
  have act := Routine.branch_runs (P:=merger g true) (Q:=merger g false)
    (show (Comparison.equal 2 3).target (Relay.enter c start wallet)=some d from test)
    (show (if d then merger g true else merger g false).Runs (Relay.enter c start wallet) (Relay.enter t loc new_)
      (4201+537*L.length+551*(fresh_).length+180*k) (c.size+2*L.length+(fresh_).length) by
      rw [show (if d then merger g true else merger g false)=merger g d by cases d <;> rfl]
      exact body)
  have go := Routine.seq_runs 0 (Routine.bank_runs _ (book start wallet) (Init.openSlot.sound 0 open_).1) act
  have size : c.size=s.size := by simp [Store.size,heap]
  have outer : (Relay.enter c start wallet).size=c.size := rfl
  have fee : Init.openSlot.cost=7 := by decide
  obtain ⟨C,E,result⟩ := History.advance session ready names
    (Init.Result_transport old ready heap heap out)
  exact ⟨F,new_,v,k,t,C,E,loc,go.mono (by omega) (by omega),result,next⟩

def clock (e : Request) (I : Inputs) (k : ℕ) :=
  4210+537*e.packet.length+551*(e.output I).length+180*k

structure Invoked (D : Physical.Directory) (h : Storage) (dir l r : ℕ) (d : Bool) (b : Point)
    (before : History.State) (e : Request) (after : History.State) (s t : Local) (i : ℕ) (f : Mate) (wallet : Wallet) (F : Mate) (new_ : Wallet) (u v : Point) (k : ℕ) : Prop where
  old : Memo.Valid D h dir l r before f
  ready : Tracked before.input d b u wallet
  eligible : Accepted e D h before.input
  entry : Published before.heap dir l r before.a before.b before.input before.loc e.point i
  slot : s.reg 0=.ptr i
  packet : s.reg 1=e.head
  input : s.heap=before.heap
  perm : Permitted before.input d b u e.side e.point e.packet
  execution : (program d).Runs (Relay.enter s before.loc wallet) (Relay.enter t after.loc new_) (clock e before.input k) (s.size+e.volume before.input)
  changed : History.Advance D h s t dir l r before.a before.b before.input before.loc e.side e.point e.packet after.a after.b after.loc
  output : t.heap=after.heap
  update : after.input=e.next before.input
  charged : Tracked (e.next before.input) d b v new_
  fee : 180*k+stock (e.next before.input) d v new_≤stock before.input d u wallet+180+180*e.packet.length
  law : Law (e.next before.input) F
  table : Table t.heap (e.next before.input) after.loc F

variable {before after : History.State} {e : Request}

theorem invoke (old : Memo.Valid D h dir l r before f)
    (ready : Tracked before.input d b u wallet) (eligible : Accepted e D h before.input)
    (entry : Published before.heap dir l r before.a before.b before.input before.loc e.point i)
    (perm : Permitted before.input d b u e.side e.point e.packet)
    (slot : s.reg 0=.ptr i) (head : s.reg 1=e.head) (heap : s.heap=before.heap) :
    ∃after t F new_ v k,Invoked D h dir l r d b before e after s t i f wallet F new_ u v k := by
  have session : Session D h s.heap dir l r before.a before.b before.input before.loc := heap ▸ old.ordinary
  obtain ⟨packet,private_⟩ := eligible.receive session
  obtain ⟨F,new_,v,k,t,C,E,loc,run,out,law,table,charge,fee⟩ := step session ready old.law (heap ▸ old.table) slot (heap ▸ entry) (head ▸ packet)
    eligible.edit eligible.away eligible.exclusive private_ perm
  refine ⟨⟨t.heap,e.next before.input,C,E,loc⟩,t,F,new_,v,k,old,ready,eligible,entry,slot,head,heap,perm,?_,out,rfl,rfl,charge,fee,law,table⟩
  rw [Request.volume,←Nat.add_assoc]
  exact run

theorem Invoked.valid (call : Invoked D h dir l r d b before e after s t i f wallet F new_ u v k) :
    Memo.Valid D h dir l r after F := by
  refine ⟨?_,?_,?_⟩
  · unfold History.State.Valid;rw [←call.output,call.update];exact call.changed.next
  · rw [call.update];exact call.law
  · rw [←call.output,call.update];exact call.table

theorem Invoked.survives (call : Invoked D h dir l r d b before e after s t i f wallet F new_ u v k)
    {q : Point} {j : ℕ} (visible : q∈before.input.visible)
    (slot : Published before.heap dir l r before.a before.b before.input before.loc q j) :
    Published after.heap dir l r after.a after.b after.input after.loc q j ∧ after.loc q=before.loc q := by
  rw [←call.output,call.update]
  have mem := upperVertices_subset _ (mem_upperChain.mp visible)
  exact ⟨call.changed.preserves _ mem _ (call.input ▸ slot),call.changed.stable _ mem⟩

theorem Invoked.bound (call : Invoked D h dir l r d b before e after s t i f wallet F new_ u v k) :
    clock e before.input k+stock after.input d v new_ ≤
      stock before.input d u wallet+4390*e.units before.input := by
  have fee := call.fee
  rw [clock,Request.units,call.update]
  omega

end Zig.Duo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
