module

public import DCH.Merger.Machine.ScanPivotNativeFenceProgress
import Mathlib.Tactic

/-! Bound both the forward climb and the reverse probes of the particular guarded execution. -/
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

namespace Sliding

variable (e : Region.Edit I d p L left right y) (front : Initial (I.replace d p L) d (I.report (I.replace d p L)))
  (safe : Safe I d p L)
include e front safe

theorem count {k : ℕ} (path : Full.Receipt I d p L f F k skipped) (change : Shift I d p L left y f F j) :
    j+((middle target_ d F).card+(late target_ d F).card)≤
      (middle I d f).card+(late I d f).card+1 := by
  let lo := floorRank I d left p y f
  let hi := rank F y (I.side (!d))
  have high : hi≤(I.side (!d)).length := rank_le
  have ord := (BaseChain.of_canonical (e.ok.side_canonical (!d))).increasing
  have sub : Finset.Ioo lo hi⊆
      ((middle I d f \ middle target_ d F) ∪ (late I d f \ late target_ d F)).image (prefixLen (I.side (!d))) := by
    intro n hn
    obtain ⟨upper,lower⟩ := Finset.mem_Ioo.mp hn
    obtain ⟨z,hit,eq⟩ := index_exists ord (lower.trans_le high)
    exact Finset.mem_image.mpr ⟨z,pays e front safe change hit (eq ▸ upper) (eq ▸ lower),eq⟩
  obtain ⟨m,l⟩ := balances e front safe change path
  have bound := ((Finset.card_le_card sub).trans Finset.card_image_le).trans (Finset.card_union_le _ _)
  have before := Finset.card_le_card m
  have later := Finset.card_le_card l
  rw [Finset.card_sdiff_of_subset m,Finset.card_sdiff_of_subset l,Nat.card_Ioo] at bound
  have step : j+lo≤hi := change.up
  omega


theorem paid (ready : Ready a I dir l r A B es) (old : Law I f) (after : Law target_ F)
    (h : Swing.Eligible I d p L y) (path : Full.Receipt I d p L f F j skipped) :
    150*j+350*skipped.length+potential target_ d F≤potential I d f+650+500*(fresh_).length := by
  have orig := path.same e.cut e.high e.away e.dis
  obtain ⟨_,_,_,prior_,_⟩ := e.shift ready old after h orig
  obtain ⟨P,Q,M,j₁,j₂,eq,move,plan,rfl⟩ := orig
  obtain ⟨rfl,rfl⟩ := same_position e.cut eq
  obtain ⟨mid,_,guards⟩ := move.sweep old e.ok e.legal.present e.prev_dis e.cut
  obtain ⟨on,starting,ending⟩ := guards y rfl e.high
  obtain ⟨same,up,down⟩ := plan.warm ready e.legal mid e.away e.dis h on (Or.inl rfl)
  have final : rank F y (I.side (!d))=rank M y (I.side (!d)) := by simp only [rank,prior,same]
  have move_ : Shift I d p L left y f F j₁ := ⟨old,after,prior_.stable,by rw [final];unfold floorRank;omega⟩
  have a := count e front safe path move_
  have b := Slide.clear e front
  have c := Finset.card_le_card (Slide.outer_sub e front)
  unfold potential
  omega

end Sliding

end Zig.Fence

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
