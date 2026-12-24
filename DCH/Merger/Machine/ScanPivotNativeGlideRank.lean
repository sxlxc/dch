module

public import DCH.Merger.Machine.ScanPivotNativeGlideMove
import Mathlib.Tactic

/-! The active guard owns the installed contact. Its new rank pays for the full forward traversal from either old contact. -/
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

theorem rank_of_hit (ok : I.Legal) (hit : Hit I g y F R) :
    rank F y (I.side g)=R.length-1 := by
  obtain ⟨tail_,part⟩ := hit.contact.part
  cases R using List.reverseRecOn with
  | nil => simp [rank,prior,hit.read,target,Option.filter]
  | append_singleton P x =>
    have cap : Ceiling (I.side g) y (some x) := by simpa using hit.contact.cap
    have eq : I.side g=P++x::tail_ := by simpa using part
    have inc := (BaseChain.of_canonical (ok.side_canonical g)).increasing
    simp [rank,prior,hit.read,target,cap.1,before_eq eq inc,Option.filter]

theorem Move.sweep (move : Move I d p right f F j)
    (law : Law I f) (ok : I.Legal) (hp : p∈I.side d) (dis : exclusive I)
    (cut : I.visible=left++p::right) :
    Law I F ∧ j≤(I.side (!d)).length ∧
    ∀y∈right.head?,y∈I.side d →
      Memo.Active F y ∧ j+rank f p (I.side (!d))≤rank F y (I.side (!d)) ∧
      j+rank f y (I.side (!d))≤rank F y (I.side (!d)) := by
  cases move with
  | still other => exact ⟨law,Nat.zero_le _,fun _ h m => False.elim (other ⟨_,h,m⟩)⟩
  | @glide y R j at_ side path =>
    have vp : p∈I.visible := by simp [cut]
    have ⟨vy,lt⟩ := advance_guard cut at_
    have init := initial_cursor dis law hp side vp vy lt
    obtain ⟨head_,prev,base⟩ := path.support vy ok init rfl
    have hy := upperVertices_subset _ (mem_upperChain.mp vy)
    have hx : target R y∈I.points := by
      unfold target
      cases eq : R.getLast? with
      | none => exact hy
      | some x => exact Tangent.side_subset _ _ (List.mem_toFinset.mpr (head_.members (List.mem_of_getLast? eq)))
    have own : y∈I.side (!(!d)) := by simpa using side
    have chosen : Hit I (!d) y (enroll f (target R y) y) R :=
      ⟨by unfold enroll;split;exact congrArg some (by assumption);simp,head_⟩
    rw [←rank_of_hit ok chosen] at prev base
    refine ⟨law.enroll hx hy (head_.directed own),le_trans (Nat.le_add_right _ _)
      (le_trans prev rank_le),?_⟩
    intro z pos _
    have eq : y=z := Option.some.inj ((show right.head?=some y from at_).symm.trans pos)
    subst z
    exact ⟨chosen.active own,prev,base⟩

end Zig.Glide

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
