module

public import DCH.Merger.Machine.ScanPivotNativeHandoffBound
import Mathlib.Tactic

/-! Tie a bank entry to its current live guard, and charge same-side moves, including backward moves sharing a contact. -/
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

namespace Zig.Handoff
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

variable {o o' : Spot} {a₀ a₁ : PositionPair}

def Matches (wallet : Wallet) (d : Bool) : Spot → Prop
  | .vertex u => ∃x,wallet d=some (u,x)
  | .done => True
  | _ => wallet d=none

def Match (wallet : Wallet) (a : PositionPair) := ∀d,Matches wallet d (a d)

theorem Matches.held (old : Matches wallet d o) : Tracked wallet d o := by
  rintro u rfl
  exact old

theorem Matches.same (old : Matches wallet d o) (eq : new_ d=wallet d) : Matches new_ d o := by
  cases o <;> simp_all only [Matches]

def Enter (I : Inputs) (d : Bool) (left : List Point) (y : Point) (o : Spot) :=
  Stride.Origin I d left y o ∨ ∃u,o=.vertex u ∧ Back.Common I d u y

theorem compatible (hit : wallet d=some (u,x)) :
    Anchor.potential I (revive f wallet d) d (.vertex u)=
      620*(I.side (!d)).length+Back.reserveAt I wallet d u false := by
  simp [Anchor.potential,Anchor.saved,Swing.Both.potential,Glide.credit,Back.reserveAt,
    Back.rank_at hit]

theorem returning (receipt : Back.Receipt I d p L f wallet F new_ k j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (cut : I.visible=left++p::y::right) (h : Swing.Eligible I d p L y)
    (matched : Matches wallet d o) (pass : Enter I d left y o) :
    Matches new_ d (.vertex y) ∧
    180*k+150*j+320*skipped.length+Anchor.potential target_ (revive F new_ d) d (.vertex y)≤
      Anchor.potential I (revive f wallet d) d o+1310 := by
  by_cases parked : Parked o
  · obtain ⟨_,_,M,pos,app,path⟩ := receipt
    obtain ⟨rfl,rfl⟩ := same_position cut pos
    have origin := pass.resolve_right (fun ⟨u,eq,_⟩ => parked u eq)
    have empty_ : wallet d=none := by
      cases o with
      | start | across => exact matched
      | vertex u => exact (parked _ rfl).elim
      | done => exact False.elim origin
    have done_ : M=wallet ∧ k=0 := by
      cases app.as_walk h.1 with
      | stayed => exact ⟨rfl,rfl⟩
      | seek pair => rw [empty_] at pair;contradiction
    obtain ⟨rfl,rfl⟩ := done_
    obtain ⟨held,fee⟩ := path.arrival ready old valid legal away dis cut h matched.held origin
    exact ⟨held _ rfl,by omega⟩
  unfold Parked at parked
  push Not at parked
  obtain ⟨u,rfl⟩ := parked
  obtain ⟨x,hit⟩ := matched.held _ rfl
  have permit : Back.Permitted I d u y false := by
    rcases pass with le|⟨v,id,co⟩
    · exact .inl le
    · cases id;exact .inr co
  obtain ⟨⟨v,link⟩,fee⟩ := receipt.direct ready old valid legal away dis cut h hit permit
  refine ⟨⟨_,link⟩,?_⟩
  rw [compatible hit,compatible link,Solo.other_after]
  omega

end Zig.Handoff

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
