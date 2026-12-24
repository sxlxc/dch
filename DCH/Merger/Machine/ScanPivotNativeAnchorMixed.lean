module

public import DCH.Merger.Machine.ScanPivotNativeAnchorIdle
import Mathlib.Tactic

/-! A single potential for both sides survives switches at boundaries. The program reads no history or accounting state. -/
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

namespace Zig.Anchor
open March Memo Glide
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

open History
abbrev PositionPair := Bool → Spot
variable {a₀ a₁ : PositionPair} {o o' : Spot} {before after : History.State} {jobs : List Request}
  {time peak : ℕ} {e : Request}

def total (I : Inputs) (f : Mate) (a : PositionPair) :=
  potential I f false (a false) + potential I f true (a true)

theorem total_split (d : Bool) :
    total I f a₀=potential I f d (a₀ d)+potential I f (!d) (a₀ (!d)) := by
  cases d
  · rfl
  · exact Nat.add_comm _ _

theorem total_cap : total I f a₀≤1240*(I.left.length+I.right.length) := by
  have left_ : potential I f true (a₀ true)≤1240*I.left.length := cap
  have right_ : potential I f false (a₀ false)≤1240*I.right.length := cap
  unfold total
  omega

def Arrive (I : Inputs) (d : Bool) (p : Point) (L : List Point) (o o' : Spot) :=
  Passage I d p L o o' ∨
    ∃b,o=.across b ∧ (∀z∈I.side (!d),b.1≤z.1) ∧ Passage I d p L .start o'

structure Motion (I : Inputs) (d : Bool) (p : Point) (L : List Point) (a b : PositionPair) : Prop where
  enter : Arrive I d p L (a d) (b d)
  rest : Parked (a (!d))
  same : b (!d)=a (!d)

theorem Receipt.combined (path : Receipt I d p L f F j skipped)
    (ready : Ready a I dir l r A B es) (law : Law I f) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) (pass : Motion I d p L a₀ a₁) :
    150*j+320*skipped.length+total target_ F a₁≤total I f a₀+470+1240*L.length := by
  have direct : 150*j+320*skipped.length+potential target_ F d (a₁ d)≤potential I f d (a₀ d)+470 := by
    rcases pass.enter with same|⟨b,eq,all_,go⟩
    · exact path.paid ready law legal away dis same
    · rw [eq,all_ahead ready.legal all_]
      exact path.paid ready law legal away dis go
  have parked := idle (p:=p) (L:=L) (I:=I) (d:=d) (f:=f) (F:=F) pass.rest
  rw [total_split d,total_split (I:=I) d,pass.same]
  omega

theorem Invoked.combined (call : Invoked D h dir l r before e after s t i f F j skipped)
    (enter : Motion before.input e.side e.point e.packet a₀ a₁) :
    clock e before.input j skipped+total after.input F a₁≤
      total before.input f a₀+3071*e.units before.input := by
  obtain ⟨_,_,ready,_⟩ := call.old.ordinary.resident.1.expose
  have fee := call.receipt.combined ready call.old.law call.eligible.edit call.eligible.away
    call.eligible.exclusive enter
  rw [call.update,clock,Request.units,Request.next]
  omega

def Through : PositionPair → Inputs → List Request → PositionPair → Prop
  | a,_,[],b => a=b
  | a,I,e::es,b => ∃mid,Motion I e.side e.point e.packet a mid ∧ Through mid (e.next I) es b

theorem Executes.combined (run : Executes D h dir l r before f jobs after F time peak j skipped)
    (h : Through a₀ before.input jobs a₁) :
    time+total after.input F a₁≤total before.input f a₀+3071*units before.input jobs := by
  induction run generalizing a₀ with
  | nil => obtain rfl : a₀=a₁ := h;simp [units]
  | cons head _ ih =>
    obtain ⟨mid,enter,rest⟩ := h
    have fee := head.combined enter
    rw [←head.update] at rest
    have later := ih rest
    rw [units,←head.update]
    omega

end Zig.Anchor

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
