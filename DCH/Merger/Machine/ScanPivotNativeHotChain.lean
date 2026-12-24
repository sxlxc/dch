module

public import DCH.Merger.Machine.ScanPivotNativeHotPrime
import Mathlib.Tactic

/-! A certificate for an input history can track a right contact through opposite-side deletion and subsequent interior calls. It describes no memory addresses or work estimates. -/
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

namespace Zig.Hot
open March Memo Trim Region Glide Turn Phase Bypass Fence
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

inductive Ticket
  | none
  | join (d : Bool) (y b : Point)
  | right (y : Point)

def Ticket.valid (I : Inputs) (f : Mate) : Ticket → Prop
  | .none => True
  | .join d y b => Public I d y ∧ Memo.Active f y ∧ f y≠some b
  | .right y => Memo.Active f y

inductive Event (I : Inputs) (d : Bool) (p : Point) (L : List Point) :
    Ticket → Ticket → Prop
  | gate {a : Ticket} (pass : Fence.Gate I d p L) : Event I d p L a .none
  | prime {a : Ticket} {y b : Point} (pass : Fence.Gate I d p L) (condition : Prime I d p y b) :
      Event I d p L a (.join d y b)
  | erase {y : Point} {left right : List Point} (safe : Safe I d p L)
      (alone : Alone I d p L left right) : Event I d p L (.join (!d) y p) (.right y)
  | interior {y : Point} (condition : Interior I d p L y) :
      Event I d p L (.right y) (.right y)

variable {α β : Ticket}

theorem Event.paid (pass : Event I d p L α β) (current : α.valid I f)
    (ready : Ready a I dir l r A B es)
    (old : Law I f) (next : Law target_ F)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (run : Bypass.Receipt I d p L f F j skipped) :
    β.valid target_ F ∧ 150*j+350*skipped.length+Fence.joint target_ F≤
      Fence.joint I f+650+800*L.length+500*(fresh_).length := by
  cases pass with
  | gate gate => exact ⟨trivial,gate.paid ready old next legal away dis run⟩
  | prime gate cond =>
    exact ⟨cond.produced gate.1.1 ready old next legal away dis run,
      gate.paid ready old next legal away dis run⟩
  | erase safe alone =>
    obtain ⟨m,active,exclude⟩ := current
    have gate : Fence.Gate I d p L :=
      ⟨safe,Or.inr (Or.inl ⟨_,_,alone⟩),Or.inl alone.sibling⟩
    exact ⟨preserve m active exclude alone old ready.legal legal away dis run,
      gate.paid ready old next legal away dis run⟩
  | interior cond =>
    obtain ⟨valid,fee⟩ := cond.paid current ready old legal away dis run
    exact ⟨valid,by omega⟩

open History
variable {before after : History.State} {jobs : List Request} {time peak : ℕ} {e : Request}

theorem Event.invoked (call : Bypass.Invoked D h dir l r before e after s t i f F j skipped)
    (event : Event before.input e.side e.point e.packet α β)
    (current : α.valid before.input f) :
    β.valid after.input F ∧ Bypass.clock e before.input j skipped+Fence.joint after.input F≤
      Fence.joint before.input f+4051*e.units before.input := by
  obtain ⟨_,_,ready,_⟩ := call.old.ordinary.resident.1.expose
  obtain ⟨valid,fee⟩ := event.paid current ready call.old.law call.law call.eligible.edit call.eligible.away
    call.eligible.exclusive call.receipt
  rw [call.update,Bypass.clock,Request.units,Request.output,Request.next]
  exact ⟨valid,by omega⟩

def Chain : Ticket → Inputs → List Request → Prop
  | _,_,[] => True
  | α,I,e::es => ∃β,Event I e.side e.point e.packet α β ∧ Chain β (e.next I) es

theorem ordinary (h : Fence.Mixed I jobs) : Chain α I jobs := by
  induction jobs generalizing I α with
  | nil => trivial
  | cons e es ih =>
    obtain ⟨enter,rest⟩ := h
    exact ⟨_,.gate enter,ih rest⟩

theorem mixed (run : Bypass.Executes D h dir l r before f jobs after F time peak j skipped)
    (pass : Chain α before.input jobs) (current : α.valid before.input f) :
    time+Fence.joint after.input F≤Fence.joint before.input f+4051*units before.input jobs := by
  induction run generalizing α with
  | nil => simp [units]
  | cons head _ ih =>
    obtain ⟨β,event,rest⟩ := pass
    obtain ⟨valid,fee⟩ := Event.invoked head event current
    rw [←head.update] at rest
    have later := ih rest valid
    rw [units,←head.update]
    omega

end Zig.Hot

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
