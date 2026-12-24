module

public import DCH.Merger.Machine.ScanPivotNativeTurnSpecialize
import Mathlib.Tactic

/-! Either side may delete a changing isolated guard and emit one fresh point of its own, interleaved with arbitrarily many opposing points. -/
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

namespace Zig.Turn
open March Memo Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point}

namespace Full
open Glide

def Isolated (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  ∃left right b y,I.visible=left++p::y::right ∧ left.getLast?=some b ∧
    b∈I.side (!d) ∧ y∈I.side (!d) ∧ p∉L ∧ Region.Single I d p L

def LocalEdit (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  Region.Switch I d p L ∨ Isolated I d p L

theorem Receipt.same (path : Receipt I d p L f F j skipped)
    (cut : I.visible=left++p::y::right) (own : y∈I.side d)
    (away : p∉I.side (!d)) (dis : exclusive target_) :
    Anchor.Receipt I d p L f F j skipped := by
  obtain ⟨P,Q,M,j₁,j₂,eq,move,plan,rfl⟩ := path
  exact ⟨P,Q,M,j₁,j₂,eq,move,plan.same cut own away dis,rfl⟩

theorem Receipt.isolated (path : Receipt I d p L f F j skipped)
    (h : Isolated I d p L) (away : p∉I.side (!d)) (dis : exclusive target_) :
    F=spliced f p L ∧ j≤(fresh_).length ∧ skipped.length≤1 := by
  obtain ⟨left,right,b,y,cut,low,own,high,gone,one⟩ := h
  obtain ⟨P,Q,M,j₁,j₂,eq,move,plan,rfl⟩ := path
  obtain ⟨rfl,rfl⟩ := same_position cut eq
  cases move with
  | glide at_ side _ =>
    have other : ∀x∈(y::right).head?,x∈I.side (!d) := by simpa using high
    exact False.elim (distinct (was_exclusive away dis) side (other _ at_) rfl)
  | still =>
    obtain ⟨_,U,V,P,Q,_,where_,survey_⟩ := plan.resolve_left (fun m => gone m.1)
    obtain ⟨rfl,rfl⟩ := same_position cut where_
    rw [Nat.zero_add]
    exact survey_.sparse (by rw [Solo.other_after];exact own) low
      (by rw [Solo.other_after];exact high) one

theorem Receipt.single (path : Receipt I d p L f F j skipped)
    (one : Region.Single I d p L) (away : p∉I.side (!d)) (dis : exclusive target_) :
    Anchor.Receipt I d p L f F j skipped ∨
      F=spliced f p L ∧ j≤(fresh_).length ∧ skipped.length≤1 := by
  obtain ⟨left,right,M,j₁,j₂,cut,move,plan,rfl⟩ := path
  rcases plan with keep|⟨gone,U,V,P,Q,piece,where_,survey_⟩
  · exact Or.inl ⟨left,right,M,j₁,j₂,cut,move,Or.inl keep,rfl⟩
  obtain ⟨rfl,rfl⟩ := same_position cut where_
  rcases survey_.reduce with old|⟨⟨rfl,_⟩,high,bound⟩
  · exact Or.inl ⟨left,right,M,j₁,j₂,cut,move,Or.inr ⟨gone,U,V,_,_,piece,cut,old⟩,rfl⟩
  right
  cases move with
  | glide at_ side _ =>
    have other := high _ at_
    rw [Solo.other_after] at other
    exact False.elim (distinct (was_exclusive away dis) side other rfl)
  | still => rw [Nat.zero_add];exact ⟨rfl,bound one⟩

theorem LocalEdit.charge (pass : LocalEdit I d p L) (ready : Ready a I dir l r A B es)
    (old : Law I f) (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (path_ : Receipt I d p L f F j skipped) :
    j≤2*((fresh_).length+1) ∧ skipped.length≤(fresh_).length+1 := by
  rcases pass with first|second
  · have single : Region.Single I d p L := by
      intro x m own
      exact False.elim (distinct dis own (by rw [Solo.other_after];exact first.2.2 m) rfl)
    rcases path_.single single away dis with orig|closed
    · exact first.charge ready old legal away dis orig
    · omega
  · have bound := path_.isolated second away dis
    omega

end Full

end Zig.Turn

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
