module

public import DCH.Merger.Machine.ScanPivotNativeRegionMark
import Mathlib.Tactic

/-! Charge each forward step except its initial endpoint to a previously unmarked sibling. All reserves are linear in the unedited source. -/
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

namespace Zig.Region
open March Memo Glide
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

theorem index_exists (ord : P.Pairwise (fun x y => x.1<y.1)) (lt : j<P.length) :
    ∃z∈P,prefixLen P z=j := by
  have h : (P.drop j)≠[] := by
    intro bad
    have len := congrArg List.length bad
    rw [List.length_drop,List.length_nil] at len
    omega
  obtain ⟨z,Q,eq⟩ := List.exists_cons_of_ne_nil h
  have split : P=P.take j++z::Q := by rw [←eq,List.take_append_drop]
  exact ⟨z,split ▸ List.mem_append_right _ List.mem_cons_self,
    (before_eq split ord).trans (List.length_take_of_le lt.le)⟩

theorem Shift.count (change : Shift I d p L left y f F j) (e : Edit I d p L left right y) :
    j+(unused target_ d F).card≤(unused I d f).card+1 := by
  let lo := floorRank I d left p y f
  let hi := rank F y (I.side (!d))
  have high : hi≤(I.side (!d)).length := rank_le
  have ord := (BaseChain.of_canonical (e.ok.side_canonical (!d))).increasing
  have sub : Finset.Ioo lo hi⊆
      (unused I d f \ unused target_ d F).image (prefixLen (I.side (!d))) := by
    intro n hn
    obtain ⟨upper,lower⟩ := Finset.mem_Ioo.mp hn
    obtain ⟨z,hit,eq⟩ := index_exists ord (lower.trans_le high)
    exact Finset.mem_image.mpr ⟨z,e.pays change hit (eq ▸ upper) (eq ▸ lower),eq⟩
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  have before := Finset.card_le_card (e.not_reset change)
  rw [Finset.card_sdiff_of_subset (e.not_reset change),Nat.card_Ioo] at bound
  have step : j+lo≤hi := change.up
  omega

def potential (I : Inputs) (d : Bool) (f : Mate) :=
  150*(unused I d f).card + 470*(exposed I d).card

theorem cap : potential I d f≤620*(I.side (!d)).length := by
  have a : (exposed I d).card≤(I.side (!d)).length :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (List.toFinset_card_le _)
  have b : (unused I d f).card≤(exposed I d).card := Finset.card_le_card (Finset.filter_subset _ _)
  unfold potential
  omega

theorem paid (ready : Ready a I dir l r A B es) (old : Law I f) (after : Law target_ F)
    (e : Edit I d p L left right y) (h : Swing.Eligible I d p L y)
    (receipt_ : Anchor.Receipt I d p L f F j skipped) :
    150*j+320*skipped.length+potential target_ d F≤potential I d f+620 := by
  obtain ⟨j₁,j₂,rfl,change,up,down⟩ := e.shift ready old after h receipt_
  have bill := change.count e
  unfold potential
  omega

end Zig.Region

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
