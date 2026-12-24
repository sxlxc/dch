module

public import DCH.Merger.Machine.ScanPivotNativePhaseMono
import Mathlib.Tactic

/-! A warm interval pays only for newly crossed support positions. All reversed steps are charged to the actual reported prefix. -/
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

def potential (I : Inputs) (d : Bool) (f : Mate) :=
  500*(outer I d).card+150*(inner I d f).card

theorem cap : potential I d f≤650*(I.side (!d)).length := by
  have a : (outer I d).card≤(I.side (!d)).length :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (List.toFinset_card_le _)
  have b : (inner I d f).card≤(I.side (!d)).length :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (List.toFinset_card_le _)
  unfold potential
  omega

namespace Slide

variable (e : Region.Edit I d p L left right y)
  (front : Initial (I.replace d p L) d (I.report (I.replace d p L)))
include e front

theorem pays (change : Shift I d p L left y f F j) (side : z∈I.side (!d))
    (lo : floorRank I d left p y f<prefixLen (I.side (!d)) z)
    (hi : prefixLen (I.side (!d)) z<rank F y (I.side (!d))) :
    z∈inner I d f \ inner target_ d F := by
  obtain ⟨old,_⟩ := Finset.mem_sdiff.mp (e.pays change side lo hi)
  obtain ⟨need,unmarked⟩ := Finset.mem_filter.mp old
  refine Finset.mem_sdiff.mpr ⟨mem_released.mpr ⟨⟨side,(is_needed need).2.1⟩,unmarked⟩,?_⟩
  intro now
  obtain ⟨m,no⟩ := mem_released.mp now
  have lt : z.1<y.1 := by
    unfold rank at hi
    cases eq : prior F y with
    | none => simp [eq] at hi
    | some q =>
      have less : prefixLen (I.side (!d)) z<prefixLen (I.side (!d)) q := by simpa [eq] using hi
      exact (lt_of_not_ge (fun ge => less.not_ge (prefix_mono ge))).trans
        (asc (show q∈prior F y from eq)).2
  have same := (e.entry change.before side lo lt).2
  exact no ⟨y,e.guard_y,free e front m same,by rw [Solo.other_after];exact hi⟩

theorem count (change : Shift I d p L left y f F j) :
    j+(inner target_ d F).card≤(inner I d f).card+1 := by
  let lo := floorRank I d left p y f
  let hi := rank F y (I.side (!d))
  have high : hi≤(I.side (!d)).length := rank_le
  have ord := (BaseChain.of_canonical (e.ok.side_canonical (!d))).increasing
  have sub : Finset.Ioo lo hi⊆
      (inner I d f \ inner target_ d F).image (prefixLen (I.side (!d))) := by
    intro n hn
    obtain ⟨upper,lower⟩ := Finset.mem_Ioo.mp hn
    obtain ⟨z,hit,eq⟩ := index_exists ord (lower.trans_le high)
    exact Finset.mem_image.mpr ⟨z,pays e front change hit (eq ▸ upper) (eq ▸ lower),eq⟩
  have bound := (Finset.card_le_card sub).trans Finset.card_image_le
  have before := Finset.card_le_card (inner_sub e front change)
  rw [Finset.card_sdiff_of_subset (inner_sub e front change),Nat.card_Ioo] at bound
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
  have a := count e front move_
  have b := clear e front
  have c := Finset.card_le_card (outer_sub e front)
  unfold potential
  omega

end Slide

end Zig.Phase

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
