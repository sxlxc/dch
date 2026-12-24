module

public import DCH.Merger.Machine.ScanPivotNativePhaseDebit
import Mathlib.Tactic

/-! Local lifecycle inequalities for expansion from one visible pivot to an arbitrarily long edited run. -/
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

namespace Zig.Phase
open March Memo Trim Region Glide Turn
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

namespace Opening

theorem paid (path : Full.Receipt I d p L f F j skipped)
    (ok : I.Legal) (old : Law I f) (dis : exclusive target_)
    (e : Gap I d p L left (y::right))
    (low : left.getLast?=some b) (block : Block target_ d fresh_) :
    150*j+350*skipped.length+potential target_ d F≤potential I d f+500 := by
  obtain ⟨P,Q,M,j₁,j₂,eq,move,plan,rfl⟩ := path
  obtain ⟨rfl,rfl⟩ := same_position e.cut eq
  cases move with
  | glide at_ side _ =>
    exact False.elim (distinct e.off side (e.final_ _ at_) rfl)
  | still =>
    obtain ⟨_,U,V,P,Q,_,where_,survey_⟩ := plan.resolve_left (fun m => e.gone m.1)
    obtain ⟨rfl,rfl⟩ := same_position e.cut where_
    have high : y∈(target_).side (!d) := by rw [Solo.other_after];exact e.final_ _ rfl
    obtain ⟨rfl,up,down⟩ := survey_paid survey_ (by rw [Solo.other_after];exact e.initial _ low)
      low high (visit e ok block)
    have outer_ := Finset.card_le_card (outer_sub e ok)
    have inner_ := Finset.card_le_card (inner_sub e ok old dis)
    rw [Finset.card_sdiff_of_subset (outer_sub e ok)] at up down
    unfold potential
    omega

theorem cleared (path : Full.Receipt I d p L f F j skipped)
    (ok : I.Legal) (old : Law I f) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) (missing : p∉(target_).points)
    (alone : Alone I d p L left right) :
    150*j+350*skipped.length+potential target_ d F≤potential I d f+350+150*(fresh_).length := by
  have off := was_exclusive away dis
  have single : Region.Single I d p L := by
    intro z m own
    exact False.elim (distinct dis own (by rw [Solo.other_after];exact alone.sibling m) rfl)
  have e : Gap I d p L left right := ⟨alone.cut,alone.initial,alone.final_,alone.gone,
    legal,missing,away,off⟩
  have bounds : F=spliced f p L ∧ j≤(fresh_).length ∧ skipped.length≤1 := by
    rcases path.single single away dis with orig|res
    · obtain ⟨rfl,rfl,rfl⟩ := alone.path off orig
      exact ⟨rfl,Nat.zero_le _,by simp⟩
    · exact res
  obtain ⟨rfl,le,bill⟩ := bounds
  have outer_ := Finset.card_le_card (outer_sub e ok)
  have inner_ := Finset.card_le_card (inner_sub e ok old dis)
  unfold potential
  omega

end Opening

def Starts (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  (Allowed I d p L ∧ Initial (I.replace d p L) d (I.report (I.replace d p L))) ∨
  (∃left right,Alone I d p L left right) ∨
  ∃left right b y,I.visible=left++p::y::right ∧ left.getLast?=some b ∧
    b∈I.side (!d) ∧ y∈I.side (!d) ∧ p∉L ∧ Block (I.replace d p L) d (I.report (I.replace d p L))

theorem paid (pass : Starts I d p L) (ready : Ready a I dir l r A B es)
    (old : Law I f) (next : Law target_ F)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (path_ : Full.Receipt I d p L f F j skipped) :
    150*j+350*skipped.length+potential target_ d F≤potential I d f+650+500*(fresh_).length := by
  rcases pass with ⟨allowed,front⟩|⟨_,_,alone⟩|⟨left,right,b,y,cut,low,own,high,gone,block⟩
  · obtain ⟨_,_,_,e,h⟩ := allowed.edit ready legal away dis
    exact Slide.paid e front ready old next h path_
  · have bound := Opening.cleared path_ ready.legal old legal away dis (absent ready legal alone.gone away) alone
    omega
  · have gap : Gap I d p L left (y::right) := ⟨cut,by simpa [low] using own,by simpa using high,
      gone,legal,absent ready legal gone away,away,was_exclusive away dis⟩
    have bound := Opening.paid path_ ready.legal old dis gap low block
    omega

end Zig.Phase

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
