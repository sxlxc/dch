module

public import DCH.Merger.Machine.ScanPivotNativePhaseTotal
import Mathlib.Tactic

/-! Test the old mixed edge against the new right guard. A single turn at the next sibling suffices, including collinear edges. -/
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

namespace Zig.Bypass
open March Memo Trim Region Glide Turn Phase
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def Chord (I : Inputs) (d : Bool) (p : Point) (left right : List Point) :=
  ∃y∈right.head?,y∈I.side d ∧ ∃x∈BridgeCode.mixed I left.getLast? p,
    Ceiling (I.side (!d)) y (some x)

theorem test_iff (vis : y∈J.visible) (low : Lower (J.side g) y x)
    (cut : J.side g=P++x::Q) (ok : J.Legal) :
    (¬∃z∈Q.head?,Scan.strictTurn x z y) ↔ Ceiling (J.side g) y (some x) := by
  constructor
  · intro blocked
    have hd := Glide.halt vis low cut ok (fun b at_ yes => blocked ⟨b,at_,yes⟩)
    simpa using hd.2
  · rintro cap ⟨z,at_,yes⟩
    obtain ⟨Q,rfl⟩ := List.head?_eq_some_iff.mp at_
    have step := Glide.forward vis low cut ok yes
    have ord := (BaseChain.of_canonical (ok.side_canonical g)).increasing
    rw [cut] at ord
    have xz := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ List.mem_cons_self
    have le := cap.2 z (subset_upperClosure _ (List.mem_toFinset.mpr step.member))
    have upper := (dual_le_right xz _).mp ((dual_eq_slope cap.1).le.trans le)
    have lower := (dual_le_left step.below _).mp le
    exact (div_lt_div_iff₀ (sub_pos.mpr step.below) (sub_pos.mpr xz)).mpr yes |>.not_ge
      (upper.trans lower)

theorem Chord.solo (hit : Chord I d p left right)
    (dis : exclusive I) (hp : p∈I.side d) (cut : I.visible=left++p::right)
    (legal : LegalReplace I d p L) (now : (target_).visible=left++fresh_++right) :
    ∃y∈right.head?,y∈(target_).side d ∧ ∀z∈fresh_,z∉(target_).side (!d) := by
  obtain ⟨y,hy,own,x,hx,cap⟩ := hit
  have ne : y≠p := fun eq => (advance_guard cut hy).2.ne' (congrArg Prod.fst eq)
  refine ⟨_,hy,keep_side own ne,?_⟩
  intro z hz mem
  have inc := upperChain_increasing (target_).points
  change List.Pairwise _ (target_).visible at inc
  rw [now] at inc
  have low := List.mem_of_mem_getLast? ((mixed_iff _ _ _ _).mp hx).1
  have xy := Phase.cmp (List.pairwise_append.mp inc).1 low hz
  have nxt := List.mem_of_mem_head? hy
  have zy := Phase.cmp inc (List.mem_append_right _ hz) nxt
  have vis : y∈(target_).visible := now ▸ List.mem_append_right _ nxt
  have start : x∈(target_).side (!d) := by
    rw [Solo.other_after];exact (Anchor.contact dis hp cut hx).1
  exact xy.not_ge ((cap.keep legal).excludes start (List.mem_filter.mp hz).1 mem vis zy)

end Zig.Bypass

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
