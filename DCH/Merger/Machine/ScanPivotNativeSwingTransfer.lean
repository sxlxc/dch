module

public import DCH.Merger.Machine.ScanPivotNativeSwingPlan
import Mathlib.Tactic

/-! The new prefix is nested in the charged one and contains every remaining opposing winner. The splice barrier is preserved. -/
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

namespace Zig.Swing
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

open Trim
variable {b : Point} {T cold_ : List Point}

theorem nested (ok : J.Legal) (vis : q∈J.visible) (yvis : y∈J.visible)
    (lt : q.1<y.1) (new_ : Head J g q R) (old : Head J g y P) :
    R⊆P := by
  intro z hz
  obtain ⟨t,last,zt⟩ := last_ge hz (by
    obtain ⟨_,cut⟩ := new_.part
    have inc := (BaseChain.of_canonical (ok.side_canonical g)).increasing
    rw [cut] at inc
    exact (List.pairwise_append.mp inc).1)
  have cap := new_.cap
  rw [last] at cap
  obtain ⟨lower_,strict⟩ := Glide.move_lower (new_.members (List.mem_of_getLast? last)) cap vis yvis lt
  have high := old.cap
  cases eq : P.getLast? with
  | none =>
    rw [eq] at high
    exact False.elim (lower_.below.not_ge
      (high _ (subset_upperClosure _ (List.mem_toFinset.mpr lower_.member))))
  | some u =>
    rw [eq] at high
    have hu := List.mem_of_getLast? eq
    have le : t.1≤u.1 := by
      by_contra! less
      exact (strict _ (old.members hu) less).not_ge ((dual_le_left lower_.below _).mp
        (high.2 _ (subset_upperClosure _ (List.mem_toFinset.mpr lower_.member))))
    obtain ⟨_,cut⟩ := old.part
    have inc := (BaseChain.of_canonical (ok.side_canonical g)).increasing
    have member := new_.members hz
    rw [cut] at inc member
    exact (List.mem_append.mp member).resolve_right (fun h =>
      (zt.trans le).not_gt ((List.pairwise_append.mp inc).2.2 _ hu _ h))

theorem move_site (site : Slice J left (arc++[q]) right g P (T++[q]) y)
    (head_ : Head J g q R) : Slice J left (arc++[q]) right g R (T++[q]) y := by
  refine ⟨site.ok,site.dis,site.cut,site.own,head_.part,?_⟩
  intro z hz own
  rcases List.mem_append.mp hz with h|h
  · exact head_.covers site.take_own h own
  · exact False.elim (distinct site.dis own (List.mem_singleton.mp h ▸ site.take_own.own_y) rfl)

theorem Plan.site (adjust : Plan J d g left P Q y R j)
    (path : Memo.Route J f d U L V left arc right g Q y P cold_ F)
    (seed : Seeded J d U L V left arc right g Q y)
    (split : J.side d=bounded U L V++V.tail) :
    (d=g → R=P) ∧ R⊆P ∧ Slice J left arc right g R Q y := by
  have site := (path.chosen seed split).site
  cases adjust with
  | off => exact ⟨fun _ => rfl,List.Subset.refl _,site⟩
  | stay on face _ => exact ⟨fun h => (on.1 h).elim,face.subset,face.site site⟩
  | @slide T R x b q j on face go high low walk =>
    obtain ⟨W,rfl⟩ := face.advance site go high
    obtain ⟨S,rfl⟩ := List.getLast?_eq_some_iff.mp high
    have vis := site.take_own.visible
    have lo := lower site (enabled_owner on low) low
    have head_ := (walk.support vis site.ok lo).1
    have lt := Memo.below site.cut (show q∈W++[q] by simp)
    exact ⟨fun h => (on.1 h).elim,nested site.ok vis site.visible lt head_
      (enabled_route path seed on).1,move_site site head_⟩

theorem Plan.chosen (adjust : Plan J d g left P Q y R j)
    (path : Memo.Route J f d U L V left arc right g Q y P cold_ F)
    (seed : Seeded J d U L V left arc right g Q y)
    (split : J.side d=bounded U L V++V.tail) :
    Chosen J d U L V left arc right g R Q y := by
  have old := path.chosen seed split
  obtain ⟨same,part,site⟩ := adjust.site path seed split
  refine ⟨site,?_,fun _ h => old.cap _ (List.mem_append.mpr ((List.mem_append.mp h).imp_left (@part _)))⟩
  by_cases eq : d=g
  · rw [same eq];exact old.barrier
  intro z hz
  obtain ⟨mem,low⟩ := old.barrier _ hz
  have own : z∈J.side d := by
    rw [split,←split_bounded]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_getLast? hz))
  have inQ := (List.mem_append.mp mem).resolve_left (fun h =>
    eq (unique_owner old.site.dis own (old.site.candidates _ h)))
  exact ⟨List.mem_append_right _ inQ,low⟩

end Zig.Swing

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
