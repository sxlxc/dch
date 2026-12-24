module

public import DCH.Merger.Machine.ScanPivotNativeHandoffMatch
import Mathlib.Tactic

/-! Determine the PM branch from the old exposed neighbors. The command does not receive the proof’s choice of guard. -/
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

theorem Exit.at_cut (h : Exit I d p u y) (cut : I.visible=left++p::right) :
    u∈left.getLast? ∧ y∈right.head? := by
  obtain ⟨_,_,P,Q,eq⟩ := h
  obtain ⟨rfl,rfl⟩ := same_position cut
    (show I.visible=(P++[u])++p::y::Q by simpa using eq)
  exact ⟨by simp,rfl⟩

theorem Exit.on (h : Exit I d p u y) (off : exclusive I) (cut : I.visible=left++p::right) :
    Trigger I d left right := by
  obtain ⟨low,high⟩ := h.at_cut cut
  refine ⟨?_,?_,_,low,h.1⟩
  · rintro ⟨z,at_,own⟩
    exact distinct off own h.2.1 (Option.some.inj (Eq.trans (Eq.symm at_) high))
  · rw [show right.head?=some y from high];simp

theorem Receipt.regular_of (r : Receipt I d p L f wallet F new_ k j skipped)
    (off : exclusive I) (cut : I.visible=left++p::right) (no : ¬Trigger I d left right) :
    Back.Receipt I d p L f wallet F new_ k j skipped := by
  cases r with
  | regular _ _ step => exact step
  | exit h _ _ => exact False.elim (no (h.on off cut))

theorem Receipt.exit_of (r : Receipt I d p L f wallet F new_ k j skipped)
    (off : exclusive I) (h : Exit I d p u y) :
    Back.Receipt I d p L f wallet F empty k j skipped ∧
      ∃R a,Climb target_ d y u R a ∧ new_=renew empty (!d) y (target R y) := by
  cases r with
  | regular cut no _ => exact False.elim (no (h.on off cut))
  | @exit v z R a _ _ _ h' step walk =>
    obtain ⟨_,_,P,Q,cut⟩ := h
    obtain ⟨low,high⟩ := h'.at_cut
      (show I.visible=(P++[u])++p::y::Q by simpa using cut)
    obtain rfl : u=v := by simpa using low
    obtain rfl : y=z := Option.some.inj high
    exact ⟨step,R,a,walk,rfl⟩

theorem Receipt.bound (r : Receipt I d p L f wallet F new_ k j skipped)
    (ok : I.Legal) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_) :
    k≤(I.side (!d)).length ∧ j≤2*(I.side (!d)).length ∧ skipped.Nodup ∧
      skipped⊆I.side (!d) ∧ ∀z∈skipped,z∉fresh_ := by
  cases r with
  | regular _ _ step | exit _ step _ => exact step.bound ok old valid legal away dis

end Zig.Handoff

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
