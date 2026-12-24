module

public import DCH.Merger.Machine.ScanPivotNativeShieldMotion
import Mathlib.Tactic

/-! Look up the source flag from the supplied public locator, perform the splice, and return a published state ready for the next request. -/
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

namespace Zig.Shield
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}
open Rebound (charge Special)
open Handoff
open History

def program : Routine 16 9 := .seq 0 (((Init.openSlot.code 0).bank 4).bank 2)
  (.branch (.equal 2 3) (merger true) (merger false))

theorem step (aux : Extra) (session : Session D h s.heap dir l r A B I start) (valid : Relay.Valid I wallet) (law : Law I f)
    (table : Table s.heap I start f)
    (slot : s.reg 0=.ptr i) (entry : Published s.heap dir l r A B I start p i)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃F new_ k j skipped t C E loc aux',Receipt I d p L f wallet F new_ k j skipped ∧
      program.Runs (wide s start wallet aux) (wide t loc new_ aux') (5907+687*L.length+551*(fresh_).length+180*k+150*j+500*charge (Special I d p L) skipped)
        (s.size+2*L.length+(fresh_).length) ∧
      Advance D h s t dir l r A B I start d p L C E loc ∧
      Relay.Valid target_ new_ ∧ Law target_ F ∧ Table t.heap target_ loc F := by
  obtain ⟨reg,es,ready,names⟩ := session.resident.1.expose
  have arg := names _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp legal.exposed)))
  obtain ⟨u,open_,heap,handle,pkt,root,test⟩ := Init.openSlot_exec (s:=s) ready rfl slot
    (by rw [arg];exact entry.field) legal away
  obtain ⟨F,new_,k,j,skip,t,es',loc,aux',path,body,⟨r',old⟩,out,_,next⟩ :=
    runs (s:=u) aux (heap ▸ session.resident) valid law (heap ▸ table) (arg ▸ handle) root
      (by rw [pkt,heap];exact packet) legal away dis private_
  have act := Routine.branch_runs (P:=merger true) (Q:=merger false)
    (show (Comparison.equal 2 3).target (wide u start wallet aux)=some d from test)
    (show (if d then merger true else merger false).Runs (wide u start wallet aux) (wide t loc new_ aux')
      (5898+687*L.length+551*(fresh_).length+180*k+150*j+500*charge (Special I d p L) skip) (u.size+2*L.length+(fresh_).length) by
      rw [show (if d then merger true else merger false)=merger d by cases d <;> rfl]
      exact body)
  have go := Routine.seq_runs 0 (Routine.bank_runs _ aux (Routine.bank_runs _ (book start wallet) (Init.openSlot.sound 0 open_).1)) act
  have size : u.size=s.size := by simp [Store.size,heap]
  have outer : (wide u start wallet aux).size=u.size := rfl
  have fee : Init.openSlot.cost=7 := by decide
  obtain ⟨C,E,result⟩ := History.advance session ready names
    (Init.Result_transport old ready heap heap out)
  exact ⟨F,new_,k,j,skip,t,C,E,loc,aux',path,go.mono (by omega) (by omega),result,next⟩

def clock (e : Request) (I : Inputs) (k j : ℕ) (skipped : List Point) :=
  5907+687*e.packet.length+551*(e.output I).length+180*k+150*j+500*charge (Special I e.side e.point e.packet) skipped

structure Invoked (D : Physical.Directory) (h : Storage) (dir l r : ℕ)
    (before : History.State) (e : Request) (after : History.State) (s t : Local) (i : ℕ) (f : Mate) (wallet : Wallet) (F : Mate) (new_ : Wallet) (k j : ℕ) (skipped : List Point) : Prop where
  old : Memo.Valid D h dir l r before f
  ready : Relay.Valid before.input wallet
  eligible : Accepted e D h before.input
  entry : Published before.heap dir l r before.a before.b before.input before.loc e.point i
  slot : s.reg 0=.ptr i
  packet : s.reg 1=e.head
  input : s.heap=before.heap
  receipt : Receipt before.input e.side e.point e.packet f wallet F new_ k j skipped
  execution : ∃aux aux',program.Runs (wide s before.loc wallet aux) (wide t after.loc new_ aux') (clock e before.input k j skipped) (s.size+e.volume before.input)
  changed : History.Advance D h s t dir l r before.a before.b before.input before.loc e.side e.point e.packet after.a after.b after.loc
  output : t.heap=after.heap
  update : after.input=e.next before.input
  charged : Relay.Valid (e.next before.input) new_
  law : Law (e.next before.input) F
  table : Table t.heap (e.next before.input) after.loc F

variable {before after : History.State} {e : Request}

theorem invoke (old : Memo.Valid D h dir l r before f)
    (ready : Relay.Valid before.input wallet) (eligible : Accepted e D h before.input)
    (entry : Published before.heap dir l r before.a before.b before.input before.loc e.point i)
    (slot : s.reg 0=.ptr i) (head : s.reg 1=e.head) (heap : s.heap=before.heap) :
    ∃after t F new_ k j skipped,Invoked D h dir l r before e after s t i f wallet F new_ k j skipped := by
  have session : Session D h s.heap dir l r before.a before.b before.input before.loc := heap ▸ old.ordinary
  obtain ⟨packet,private_⟩ := eligible.receive session
  obtain ⟨F,new_,k,j,skipped,t,C,E,loc,aux',path,run,out,charge,law,table⟩ := step (fun _ => .nil) session ready old.law (heap ▸ old.table) slot (heap ▸ entry) (head ▸ packet)
    eligible.edit eligible.away eligible.exclusive private_
  refine ⟨⟨t.heap,e.next before.input,C,E,loc⟩,t,F,new_,k,j,skipped,old,ready,eligible,entry,slot,head,heap,path,?_,out,rfl,rfl,charge,law,table⟩
  rw [Request.volume,←Nat.add_assoc]
  exact ⟨_,aux',run⟩

theorem Invoked.valid (call : Invoked D h dir l r before e after s t i f wallet F new_ k j skipped) :
    Memo.Valid D h dir l r after F := by
  refine ⟨?_,?_,?_⟩
  · unfold History.State.Valid;rw [←call.output,call.update];exact call.changed.next
  · rw [call.update];exact call.law
  · rw [←call.output,call.update];exact call.table

theorem Invoked.survives (call : Invoked D h dir l r before e after s t i f wallet F new_ k j skipped)
    {q : Point} {j : ℕ} (visible : q∈before.input.visible)
    (slot : Published before.heap dir l r before.a before.b before.input before.loc q j) :
    Published after.heap dir l r after.a after.b after.input after.loc q j ∧ after.loc q=before.loc q := by
  rw [←call.output,call.update]
  have mem := upperVertices_subset _ (mem_upperChain.mp visible)
  exact ⟨call.changed.preserves _ mem _ (call.input ▸ slot),call.changed.stable _ mem⟩

theorem Invoked.bound (call : Invoked D h dir l r before e after s t i f wallet F new_ k j skipped) :
    k≤(before.input.side (!e.side)).length ∧ j≤2*(before.input.side (!e.side)).length ∧ skipped.Nodup ∧ skipped⊆before.input.side (!e.side) ∧
      ∀x∈skipped,x∉e.output before.input := by
  obtain ⟨_,_,ready,_⟩ := call.old.ordinary.resident.1.expose
  exact call.receipt.bound ready.legal call.old.law call.ready call.eligible.edit call.eligible.away call.eligible.exclusive


end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
