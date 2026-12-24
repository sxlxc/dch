module

public import DCH.Merger.Machine.ScanPivotNativeFenceActive
import Mathlib.Tactic

/-! A disappearing point with only opposite neighbors cannot lie in a band that was paying for a later turn. -/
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

namespace Zig.Fence
open March Memo Trim Region Glide Turn Phase Bypass
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

theorem chord_paid (e : Bypass.Pass I d p L left right y b) (old : Law I f) (safe : Safe I d p L) :
    potential target_ d (Bypass.kept f p L)≤potential I d f := by
  have u := Finset.card_le_card e.outer_sub
  have m := Finset.card_le_card (middle_sub e.ok e.legal e.away safe e.outer_sub (e.inner_sub old)
    (fun _ => next e.ok e.legal e.away safe e.window))
  have l := Finset.card_le_card (late_splice e.ok old e.legal e.away e.off e.dis safe e.cut e.window.initial
    (fun _ _ _ _ => e.band))
  rw [Bypass.kept,ite_eq_right e.gone]
  unfold potential
  omega

namespace Clearing
open Phase.Opening

theorem balances (e : Gap I d p L left right) (ok : I.Legal)
    (old : Law I f) (dis : exclusive target_) (safe : Safe I d p L) :
    middle target_ d (spliced f p L)⊆middle I d f ∧ late target_ d (spliced f p L)⊆late I d f := by
  refine ⟨middle_sub ok e.legal e.away safe (outer_sub e ok) (inner_sub e ok old dis) ?_,
    late_splice ok old e.legal e.away e.off dis safe e.cut e.initial ?_⟩
  · intro z m h inside
    exact False.elim (e.far (inside.needed ok (m.before e.legal e.away)) (h.band inside))
  · intro _ m inside _ near
    exact e.unchanged near (e.far (inside.needed ok m))

theorem paid (safe : Safe I d p L) (path : Full.Receipt I d p L f F j skipped)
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
    obtain ⟨m,l⟩ := balances e ok old dis safe
    have firstM := Finset.card_le_card m
    have firstL := Finset.card_le_card l
    rw [Finset.card_sdiff_of_subset (outer_sub e ok)] at up down
    unfold potential
    omega

theorem cleared (safe : Safe I d p L) (path : Full.Receipt I d p L f F j skipped)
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
  obtain ⟨m,l⟩ := balances e ok old dis safe
  have firstM := Finset.card_le_card m
  have firstL := Finset.card_le_card l
  unfold potential
  omega

end Clearing

end Zig.Fence

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
