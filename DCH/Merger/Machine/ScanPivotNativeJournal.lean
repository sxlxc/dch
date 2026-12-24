module

public import DCH.Merger.Machine.ScanPivotNativeContinue
public import DCH.Merger.Machine.LiveSpace
import Mathlib.Tactic

/-! Model a sequence of separate public invocations. Each invocation explicitly takes a published slot and the caller’s packet head in registers zero and one. The heap, directory and both source headers persist across the calls. -/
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

namespace History

theorem Session.private_size (session : Session D h k dir l r A B I start) :
    ∃reg es, Ready ⟨reg,k⟩ I dir l r A B es ∧
      (∀q∈(A++B).map Cell.point,locate es q=start q) ∧
      (owned dir l r A B es).length≤3+2*(I.left.length+I.right.length) := by
  obtain ⟨reg,es,ready,names⟩ := session.resident.1.expose
  refine ⟨reg,es,ready,names,?_⟩
  have subset : (es.map (fun e => e.group.primary.point)).toFinset⊆((A++B).map Cell.point).toFinset := by
    intro q hq
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hq)
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (ready.primary_in he))
  have sizes := (Finset.card_le_card subset).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup ready.points] at sizes
  have left_ := congrArg List.length ready.left
  have right_ := congrArg List.length ready.right
  simp only [owned,addresses,List.length_cons,List.length_nil,List.length_append,List.length_map] at sizes left_ right_ ⊢
  omega

structure Request where
  side : Bool
  point : Point
  packet : List Point
  head : Word

namespace Request

def next (e : Request) (I : Inputs) := I.replace e.side e.point e.packet
def output (e : Request) (I : Inputs) := I.report (e.next I)
def clock (e : Request) (I : Inputs) := 446+287*e.packet.length+377*(e.output I).length
def volume (e : Request) (I : Inputs) := 2*e.packet.length+(e.output I).length
def units (e : Request) (I : Inputs) := 1+e.packet.length+(e.output I).length

structure Legal (e : Request) (D : Physical.Directory) (h : Storage) (I : Inputs) : Prop where
  packet : Packet D h e.packet e.head
  edit : LegalReplace I e.side e.point e.packet
  away : e.point∉I.side (!e.side)
  exclusive : BridgeCode.exclusive (e.next I)
  shape : e.point∉e.packet → March.Allowed I (e.next I) e.point e.packet

theorem Legal.admit {e : Request} (legal : e.Legal D h I)
    (session : Session D h k dir l r A B I start) :
    Packet D k e.packet e.head ∧ ∀q∈e.packet,D.base q∉[dir,l,r] := by
  obtain ⟨xs,entry,chain,pts,bases⟩ := legal.packet.contents
  refine ⟨⟨xs,entry,session.ext.chain chain,pts,bases⟩,?_⟩
  intro q hq
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (pts ▸ hq)
  obtain ⟨_,_,lk,_⟩ := SourceSplice.Chain.hasPayload chain hx
  rw [←bases _ hx]
  exact (session.private_ _ (Finmap.mem_of_lookup_eq_some lk)).header

end Request

structure State where
  heap : Storage
  input : Inputs
  a : List Cell
  b : List Cell
  loc : Point → ℕ

def State.Valid (w : State) (D : Physical.Directory) (h : Storage) (dir l r : ℕ) : Prop :=
  Session D h w.heap dir l r w.a w.b w.input w.loc

structure Invoked (D : Physical.Directory) (h : Storage) (dir l r : ℕ)
    (before : State) (e : Request) (after : State) (s t : Local) (i : ℕ) : Prop where
  old : before.Valid D h dir l r
  eligible : e.Legal D h before.input
  entry : Published before.heap dir l r before.a before.b before.input before.loc e.point i
  slot : s.reg 0=.ptr i
  packet : s.reg 1=e.head
  input : s.heap=before.heap
  execution : program.Runs s t (e.clock before.input) (s.size+e.volume before.input)
  changed : Advance D h s t dir l r before.a before.b before.input before.loc e.side e.point e.packet after.a after.b after.loc
  output : t.heap=after.heap
  update : after.input=e.next before.input

theorem invoke {before : State} {e : Request} (old : before.Valid D h dir l r)
    (eligible : e.Legal D h before.input)
    (entry : Published before.heap dir l r before.a before.b before.input before.loc e.point i)
    (slot : s.reg 0=.ptr i) (head : s.reg 1=e.head) (heap : s.heap=before.heap) :
    ∃after t,Invoked D h dir l r before e after s t i := by
  have session : Session D h s.heap dir l r before.a before.b before.input before.loc := heap ▸ old
  obtain ⟨packet,private_⟩ := eligible.admit session
  obtain ⟨t,C,E,loc,run,out⟩ := step session slot (heap ▸ entry) (head ▸ packet)
    eligible.edit eligible.away eligible.exclusive private_ eligible.shape
  refine ⟨⟨t.heap,e.next before.input,C,E,loc⟩,t,old,eligible,entry,slot,head,heap,?_,out,rfl,rfl⟩
  rw [Request.volume,←Nat.add_assoc]
  exact run

end History

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
