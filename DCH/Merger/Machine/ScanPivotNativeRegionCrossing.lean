module

public import DCH.Merger.Machine.ScanPivotNativeRegionArc
import Mathlib.Tactic

/-! At a boundary whose entire output is opposing, rank gains and both search traversals are paid directly by that output. -/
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

variable {b u v : Point} {j₁ j₂ : ℕ}

namespace Edit

variable (e : Edit I d p L left right y)
include e

theorem live (m : z∈FreshZone I d p) : Live left.getLast? z := by
  intro a ha
  have adj := (prev_iff e.cut).mp ha
  exact lt_of_not_ge (fun le => (Finset.mem_filter.mp m).2
    ⟨_,e.initial _ ha,mem_upperChain.mpr adj.1,le,adj.2.2.1⟩)

theorem clear (out : fresh_⊆I.side (!d)) :
    (FreshZone I d p).card≤(FreshZone target_ d y).card+(fresh_).length := by
  have sub : FreshZone I d p ⊆ FreshZone target_ d y ∪ (fresh_).toFinset := by
    intro z hz
    have own : z∈(target_).side (!d) := by
      rw [Solo.other_after];exact List.mem_toFinset.mp (Finset.mem_filter.mp hz).1
    by_cases mem : z∈FreshZone target_ d y
    · exact Finset.mem_union_left _ mem
    have exists_ : ∃a,Barrier target_ d a ∧ z.1≤a.1 ∧ a.1<y.1 := by
      by_contra none_
      apply mem
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr own,?_⟩
      rintro ⟨a,h,vis,lo,hi⟩
      exact none_ ⟨_,⟨h,vis⟩,lo,hi⟩
    obtain ⟨a,wall,lo,hi⟩ := exists_
    have vis := wall.2
    rw [e.after] at vis
    have ord := upperChain_increasing (target_).points
    change List.Pairwise _ (target_).visible at ord
    rw [e.after] at ord
    obtain ⟨ord,tail_,_⟩ := List.pairwise_append.mp ord
    have within : a∈left++fresh_ := by
      refine (List.mem_append.mp vis).resolve_right ?_
      intro later
      rcases List.mem_cons.mp later with rfl|past
      · exact hi.false
      · exact hi.asymm ((List.pairwise_cons.mp tail_).1 _ past)
    obtain ⟨b,at_,le⟩ := Trim.last_ge within ord
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (placed e.legal.result e.after
      (by rw [Solo.other_after];exact e.initial) (by rw [Solo.other_after];exact out)
      own (e.live hz) ⟨_,at_,lo.trans le⟩))
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (List.toFinset_card_le _) _))

theorem gain (out : fresh_⊆I.side (!d)) (law : Law I f) (done_ : Law I F)
    (side : z∈I.side (!d))
    (lo : floorRank I d left p y f<prefixLen (I.side (!d)) z)
    (hi : prefixLen (I.side (!d)) z<rank F y (I.side (!d))) : z∈fresh_ := by
  unfold rank at hi
  cases eq : prior F y with
  | none => simp [eq] at hi
  | some q =>
    have less : prefixLen (I.side (!d)) z<prefixLen (I.side (!d)) q := by simpa [eq] using hi
    have lt := lt_of_not_ge (fun ge => less.not_ge (prefix_mono ge))
    have low : Live left.getLast? z := by
      intro a ha
      by_contra! before
      have bound := (prefix_mono before).trans (Anchor.seeded_floor e.prev_dis law e.legal.present e.cut ha
        (e.initial _ ha))
      exact lo.not_ge (bound.trans (le_max_left _ _))
    obtain ⟨own,cap⟩ := held e.prev_dis done_ e.high eq
    apply close_ e.legal.result e.after _ _ _ low _ (cap.keep e.legal) lt <;> rw [Solo.other_after]
    · exact e.initial
    · exact out
    · exact side
    · exact own

theorem bill_gain (out : fresh_⊆I.side (!d)) (law : Law I f) (done_ : Law I F)
    (high : j+floorRank I d left p y f≤rank F y (I.side (!d))) :
    j≤(fresh_).length+1 := by
  let lo := floorRank I d left p y f
  let hi := rank F y (I.side (!d))
  have cap : hi≤(I.side (!d)).length := rank_le
  have ord := (BaseChain.of_canonical (e.ok.side_canonical (!d))).increasing
  have sub : Finset.Ioo lo hi⊆(fresh_).toFinset.image (prefixLen (I.side (!d))) := by
    intro n hn
    obtain ⟨upper,lower⟩ := Finset.mem_Ioo.mp hn
    obtain ⟨z,hit,eq⟩ := index_exists ord (lower.trans_le cap)
    exact Finset.mem_image.mpr ⟨z,List.mem_toFinset.mpr (e.gain out law done_ hit
      (eq ▸ upper) (eq ▸ lower)),eq⟩
  have bound := (Finset.card_le_card sub).trans (Finset.card_image_le.trans (List.toFinset_card_le _))
  rw [Nat.card_Ioo] at bound
  change j+lo≤hi at high
  omega

end Edit

end Zig.Region

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
