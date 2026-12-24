module

public import DCH.Merger.Machine.ScanPivotNativeRelayRelease
import Mathlib.Tactic

/-! Combine both moving contacts. The cost inequality and preservation of the indicated fingers hold on the one physical execution. -/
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

namespace Zig.Relay
open March Memo Trim Glide Region Anchor
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet new_ : Wallet}

open History
variable {a₀ a₁ : PositionPair} {o o' : Spot} {before after : History.State} {jobs : List Request}
  {time peak : ℕ} {e : Request}

def total (I : Inputs) (f : Mate) (w : Wallet) (a : PositionPair) :=
  Anchor.potential I (revive f w false) false (a false) +
  Anchor.potential I (revive f w true) true (a true)

theorem total_split (d : Bool) :
    total I f wallet a₀=Anchor.potential I (revive f wallet d) d (a₀ d)+
      Anchor.potential I (revive f wallet (!d)) (!d) (a₀ (!d)) := by
  cases d
  · rfl
  · exact Nat.add_comm _ _

theorem total_cap : total I f wallet a₀≤1240*(I.left.length+I.right.length) := by
  have low : Anchor.potential I (revive f wallet true) true (a₀ true)≤1240*I.left.length := Anchor.cap
  have high : Anchor.potential I (revive f wallet false) false (a₀ false)≤1240*I.right.length := Anchor.cap
  unfold total
  omega

def Live (w : Wallet) (a : PositionPair) := ∀d,Tracked w d (a d)

structure Motion (I : Inputs) (d : Bool) (p : Point) (L : List Point) (a b : PositionPair) : Prop where
  move : Advance I d p L (a d) (b d)
  rest : Yield I d p (a (!d)) (b (!d))

theorem combined (path : Receipt I d p L f wallet F new_ j skipped)
    (ready : Ready a I dir l r A B es) (law : Law I f) (valid : Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (live : Live wallet a₀) (pass : Motion I d p L a₀ a₁) :
    Live new_ a₁ ∧
    150*j+320*skipped.length+total target_ F new_ a₁≤total I f wallet a₀+620+1240*L.length := by
  obtain ⟨active,direct⟩ := path.advance ready law valid legal away dis pass.move
  obtain ⟨idle_,rest⟩ := path.yield_ ready.legal valid legal away dis (live _) pass.rest
  constructor
  · intro g
    by_cases side : g=d
    · exact side ▸ active
    have id : g=(!d) := by cases g <;> cases d <;> first |rfl|contradiction
    exact id ▸ idle_
  · rw [total_split d,total_split (I:=I) d];omega

theorem invoked (call : Invoked D h dir l r before e after s t i f wallet F new_ j skipped)
    (live : Live wallet a₀) (enter : Motion before.input e.side e.point e.packet a₀ a₁) :
    Live new_ a₁ ∧ clock e before.input j skipped+total after.input F new_ a₁≤
      total before.input f wallet a₀+3326*e.units before.input := by
  obtain ⟨_,_,ready,_⟩ := call.old.ordinary.resident.1.expose
  obtain ⟨held,fee⟩ := combined call.receipt ready call.old.law call.ready call.eligible.edit
    call.eligible.away call.eligible.exclusive live enter
  rw [call.update,clock,Request.units,Request.next]
  exact ⟨held,by omega⟩

def Through : PositionPair → Inputs → List Request → PositionPair → Prop
  | a,_,[],b => a=b
  | a,I,e::es,b => ∃mid,Motion I e.side e.point e.packet a mid ∧ Through mid (e.next I) es b

theorem mixed (run : Executes D h dir l r before f wallet jobs after F new_ time peak j skipped)
    (live : Live wallet a₀) (h : Through a₀ before.input jobs a₁) :
    Live new_ a₁ ∧ time+total after.input F new_ a₁≤total before.input f wallet a₀+
      3326*units before.input jobs := by
  induction run generalizing a₀ with
  | nil => obtain rfl : a₀=a₁ := h;exact ⟨live,by simp [units]⟩
  | cons head _ ih =>
    obtain ⟨mid,enter,rest⟩ := h
    obtain ⟨held,fee⟩ := invoked head live enter
    rw [←head.update] at rest
    obtain ⟨done_,later⟩ := ih held rest
    rw [units,←head.update]
    exact ⟨done_,by omega⟩

end Zig.Relay

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
