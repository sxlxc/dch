module

public import DCH.Merger.Machine.ScanPivotNativeGlideStart
import Mathlib.Tactic

/-! A successor traversal ends on the first supporting edge. Collinear ties keep the earlier contact. -/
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

theorem forward (vis : y∈J.visible) (low : Lower (J.side g) y x)
    (cut : J.side g=P++x::z::Q) (ok : J.Legal)
    (move : Scan.strictTurn x z y) : Lower (J.side g) y z := by
  have ord := (BaseChain.of_canonical (ok.side_canonical g)).increasing
  rw [cut] at ord
  obtain ⟨_,sort_,sep⟩ := List.pairwise_append.mp ord
  have xz := (List.pairwise_cons.mp sort_).1 _ List.mem_cons_self
  have mz : z∈J.side g := cut ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hz := Tangent.side_subset _ _ (List.mem_toFinset.mpr mz)
  have zy : z.1<y.1 := by
    rcases lt_trichotomy z.1 y.1 with good|eq|lt
    · exact good
    · have up : (y.1,z.2)∈upperClosure J.points := by rw [←eq];exact subset_upperClosure _ hz
      have top := upperVertex_top (mem_upperChain.mp vis) up
      unfold Scan.strictTurn at move
      rw [←eq,sub_self,mul_zero] at move
      exact ((mul_nonneg (sub_nonneg.mpr top) (sub_nonneg.mpr xz.le)).not_gt move).elim
    · have rev := turn (mem_upperChain.mp vis) (Tangent.side_subset _ _ (List.mem_toFinset.mpr low.member))
        hz low.below lt
      unfold Scan.strictTurn at move rev
      linarith
  have drop : edgeSlope z y<edgeSlope x y := by
    rw [←dual_lt_left low.below,←dual_eq_slope zy,dual_lt_left xz]
    exact (div_lt_div_iff₀ (sub_pos.mpr zy) (sub_pos.mpr xz)).mpr move
  refine ⟨mz,zy,?_⟩
  intro b mb lt
  have hb := mb
  rw [cut] at hb
  rcases List.mem_append.mp hb with h|h
  · exact drop.le.trans (low.earlier _ mb (sep _ h _ List.mem_cons_self))
  rcases List.mem_cons.mp h with rfl|tail_
  · exact drop.le
  rcases List.mem_cons.mp tail_ with rfl|end_
  · exact lt.false.elim
  · exact (lt.asymm ((List.pairwise_cons.mp (List.pairwise_cons.mp sort_).2).1 _ end_)).elim

theorem halt (vis : y∈J.visible) (low : Lower (J.side g) y x)
    (cut : J.side g=P++x::Q) (ok : J.Legal)
    (stop : ∀b∈Q.head?,¬Scan.strictTurn x b y) :
    Head J g y (P++[x]) := by
  have ord := (BaseChain.of_canonical (ok.side_canonical g)).increasing
  rw [cut] at ord
  obtain ⟨_,sort_,sep⟩ := List.pairwise_append.mp ord
  refine ⟨⟨Q,by simp [cut]⟩,?_⟩
  rw [List.getLast?_concat]
  apply low_support low.below vis low.member
  intro z mz zy
  have hz := mz
  rw [cut] at hz
  rcases List.mem_append.mp hz with h|h
  · exact low.earlier _ mz (sep _ h _ List.mem_cons_self)
  rcases List.mem_cons.mp h with rfl|hz
  · exact le_rfl
  have xz := (List.pairwise_cons.mp sort_).1 _ hz
  cases Q with
  | nil => simp at hz
  | cons b tail_ =>
    have xb := (List.pairwise_cons.mp sort_).1 b List.mem_cons_self
    have bz : b.1≤z.1 := by
      rcases List.mem_cons.mp hz with rfl|h
      · exact le_rfl
      · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp sort_).2).1 _ h).le
    have by_ := bz.trans_lt zy
    have lower : edgeSlope x b≤edgeSlope b y :=
      (div_le_div_iff₀ (sub_pos.mpr xb) (sub_pos.mpr by_)).mpr (not_lt.mp (stop _ rfl))
    have check : edgeSlope x b≤edgeSlope x y := by
      rw [←dual_le_left low.below,dual_eq_slope xb,dual_le_left by_]
      exact lower
    rw [←dual_le_left zy,←dual_eq_slope low.below,dual_le_right xz]
    apply le_trans _ check
    rcases List.mem_cons.mp hz with rfl|h
    · exact le_rfl
    have vb : b∈upperVertices (J.side g).toFinset := by
      apply mem_upperChain.mp;rw [←ok.side_canonical,cut];simp
    have lt := (List.pairwise_cons.mp (List.pairwise_cons.mp sort_).2).1 _ h
    rw [←dual_le_right xz,dual_eq_slope xb,dual_le_right lt]
    exact (upperVertex_slopes vb (List.mem_toFinset.mpr low.member) (List.mem_toFinset.mpr mz) xb lt).le

end Zig.Glide

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
