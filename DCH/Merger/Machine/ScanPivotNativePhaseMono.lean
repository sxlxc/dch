module

public import DCH.Merger.Machine.ScanPivotNativePhasePrefix
import Mathlib.Tactic

/-! For edits at the start of a longer run, persistent contacts cannot return to an earlier phase. -/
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

theorem first (ok : I.Legal) (cut : I.visible=left++p::right)
    (initial : ∀a∈left.getLast?,a∈I.side (!d)) (m : Hidden I d z)
    (near : Band I d p z) (own : x∈I.side (!d))
    (cap : Ceiling (I.side (!d)) p (some x)) (lt : z.1<x.1) :
    False := by
  cases at_ : left.getLast? with
  | none =>
    obtain rfl := List.getLast?_eq_none_iff.mp at_
    exact cap.1.not_ge (at_start cut own)
  | some a =>
    have adj := (prev_iff cut).mp at_
    exact (beyond_edge ok adj (initial _ at_) m.1 own cap lt).not_gt
      ((near _ ⟨initial _ at_,mem_upperChain.mpr adj.1⟩).mp adj.2.2.1)

namespace Slide

variable (e : Region.Edit I d p L left right y)
  (front : Initial (I.replace d p L) d (I.report (I.replace d p L)))
include e front

theorem persistent (m : Hidden target_ d z) (old : Inside I d z) : Inside target_ d z := by
  obtain ⟨u,x,vis,near,own,cap,lt⟩ := old
  have ne : u≠p := by
    rintro rfl
    exact first e.ok e.cut e.initial (m.before e.legal e.away) near own cap lt
  exact ⟨u,x,⟨keep_side vis.1 ne,e.legal.survivors vis.2 ne⟩,steady e front m vis near ne,
    (by rw [Solo.other_after];exact own),cap.keep e.legal,lt⟩

theorem outer_sub : outer target_ d⊆outer I d := by
  intro z hz
  obtain ⟨m,n⟩ := mem_released.mp hz
  exact mem_released.mpr ⟨m.before e.legal e.away,fun old => n (persistent e front m old)⟩

theorem inner_sub (move : Shift I d p L left y f F j) : inner target_ d F⊆inner I d f := by
  intro z hz
  obtain ⟨m,n⟩ := mem_released.mp hz
  refine mem_released.mpr ⟨m.before e.legal e.away,?_⟩
  intro mark
  have next := persistent e front m (marked_inside mark move.before e.prev_dis)
  exact n (e.carried move (next.needed e.legal.result m) mark)

theorem clear :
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
    have ha : a∈fresh_ := by
      apply List.mem_filter.mpr
      refine ⟨wall.2,decide_eq_true ?_⟩
      intro seen
      have m : Barrier I d a := ⟨by rw [←Solo.other_after I d p L];exact wall.1,seen⟩
      exact (Finset.mem_filter.mp hz).2 ⟨_,m.1,m.2,lo,(e.pair e.away _ m).mpr hi⟩
    exact Finset.mem_union_right _ (List.mem_toFinset.mpr (reported e.legal.result e.after
      (by rw [Solo.other_after];exact e.initial) front own (e.live hz) ha wall.1 lo))
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (List.toFinset_card_le _) _))

end Slide

end Zig.Phase

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
