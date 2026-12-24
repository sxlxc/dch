module

public import DCH.Merger.Machine.ScanPivotNativeGlideStep
import Mathlib.Tactic

/-! Each slot call carries its actual forward probe count and the list of any residual backward skips. -/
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

namespace Zig.Glide
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}
open History

def clock (e : Request) (I : Inputs) (j : ℕ) (skipped : List Point) :=
  2077+357*e.packet.length+371*(e.output I).length+150*j+320*skipped.length

structure Invoked (D : Physical.Directory) (h : Storage) (dir l r : ℕ)
    (before : History.State) (e : Request) (after : History.State) (s t : Local) (i : ℕ) (f F : Mate) (j : ℕ) (skipped : List Point) : Prop where
  old : Memo.Valid D h dir l r before f
  eligible : Accepted e D h before.input
  entry : Published before.heap dir l r before.a before.b before.input before.loc e.point i
  slot : s.reg 0=.ptr i
  packet : s.reg 1=e.head
  input : s.heap=before.heap
  receipt : Receipt before.input e.side e.point e.packet f F j skipped
  execution : program.Runs s t (clock e before.input j skipped) (s.size+e.volume before.input)
  changed : Advance D h s t dir l r before.a before.b before.input before.loc e.side e.point e.packet after.a after.b after.loc
  output : t.heap=after.heap
  update : after.input=e.next before.input
  law : Law (e.next before.input) F
  table : Table t.heap (e.next before.input) after.loc F

variable {before after : History.State} {e : Request}

theorem invoke (old : Memo.Valid D h dir l r before f)
    (eligible : Accepted e D h before.input)
    (entry : Published before.heap dir l r before.a before.b before.input before.loc e.point i)
    (slot : s.reg 0=.ptr i) (head : s.reg 1=e.head) (heap : s.heap=before.heap) :
    ∃after t F j skipped,Invoked D h dir l r before e after s t i f F j skipped := by
  have session : Session D h s.heap dir l r before.a before.b before.input before.loc := heap ▸ old.ordinary
  obtain ⟨packet,private_⟩ := eligible.receive session
  obtain ⟨F,j,skipped,t,C,E,loc,path,run,out,law,table⟩ := step session old.law (heap ▸ old.table) slot (heap ▸ entry) (head ▸ packet)
    eligible.edit eligible.away eligible.exclusive private_
  refine ⟨⟨t.heap,e.next before.input,C,E,loc⟩,t,F,j,skipped,old,eligible,entry,slot,head,heap,path,?_,out,rfl,rfl,law,table⟩
  rw [Request.volume,←Nat.add_assoc]
  exact run

theorem Invoked.valid (call : Invoked D h dir l r before e after s t i f F j skipped) :
    Memo.Valid D h dir l r after F := by
  refine ⟨?_,?_,?_⟩
  · unfold History.State.Valid;rw [←call.output,call.update];exact call.changed.next
  · rw [call.update];exact call.law
  · rw [←call.output,call.update];exact call.table

theorem Invoked.survives (call : Invoked D h dir l r before e after s t i f F j skipped)
    {q : Point} {j : ℕ} (visible : q∈before.input.visible)
    (slot : Published before.heap dir l r before.a before.b before.input before.loc q j) :
    Published after.heap dir l r after.a after.b after.input after.loc q j ∧ after.loc q=before.loc q := by
  rw [←call.output,call.update]
  have mem := upperVertices_subset _ (mem_upperChain.mp visible)
  exact ⟨call.changed.preserves _ mem _ (call.input ▸ slot),call.changed.stable _ mem⟩




theorem Invoked.bound (call : Invoked D h dir l r before e after s t i f F j skipped) :
    j≤(before.input.side (!e.side)).length ∧ skipped.Nodup ∧ skipped⊆before.input.side (!e.side) ∧
      ∀x∈skipped,x∉e.output before.input := by
  obtain ⟨_,_,ready,_⟩ := call.old.ordinary.resident.1.expose
  exact call.receipt.bound ready.legal call.old.law call.eligible.edit call.eligible.away call.eligible.exclusive

theorem Invoked.warm (call : Invoked D h dir l r before e after s t i f F j skipped)
    (high : Next before.input e.side e.point y) (pos : x=e.point ∨ x=y) :
    150*j+credit after.input F e.side y≤credit before.input f e.side x ∧
      (Screened before.input e.side e.point y → skipped=[]) := by
  obtain ⟨_,_,ready,_⟩ := call.old.ordinary.resident.1.expose
  rw [call.update]
  exact call.receipt.warm ready call.old.law call.eligible.edit call.eligible.away call.eligible.exclusive high pos

theorem Invoked.paid (call : Invoked D h dir l r before e after s t i f F j skipped)
    (screen : Screened before.input e.side e.point y) (pos : x=e.point ∨ x=y) :
    clock e before.input j skipped+credit after.input F e.side y≤
      credit before.input f e.side x+2077*e.units before.input := by
  have high : Next before.input e.side e.point y := by
    obtain ⟨own,l,r,cut,_⟩ := screen
    exact ⟨own,l,r,cut⟩
  obtain ⟨fee,empty⟩ := call.warm high pos
  rw [clock,empty screen,List.length_nil,Request.units]
  omega

end Zig.Glide

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
