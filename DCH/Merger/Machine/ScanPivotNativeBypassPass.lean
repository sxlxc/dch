module

public import DCH.Merger.Machine.ScanPivotNativeBypassCall
import Mathlib.Tactic

/-! A chord across the edit blocks all marked vertices between its mixed endpoint and any selected contact. This permits an arbitrary number of newly visible edited vertices. -/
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

theorem beyond (ok : J.Legal) (base : Ceiling (J.side g) y (some b))
    (own : b∈J.side g) (m : z∈J.side g) (h : x∈J.side g)
    (cap : Ceiling (J.side g) y (some x)) (lt : z.1<x.1) : z.1≤b.1 := by
  by_contra! gt
  have turn_ := upperVertex_slopes (member ok m) (List.mem_toFinset.mpr own)
    (List.mem_toFinset.mpr h) gt lt
  have lower := (dual_le_right gt _).mp ((dual_eq_slope base.1).le.trans
    (base.2 _ (subset_upperClosure _ (List.mem_toFinset.mpr m))))
  have upper := (dual_le_left cap.1 _).mp (base.2 _ (subset_upperClosure _ (List.mem_toFinset.mpr h)))
  have bound := (dual_le_left lt _).mp ((dual_eq_slope cap.1).le.trans
    (cap.2 _ (subset_upperClosure _ (List.mem_toFinset.mpr m))))
  exact turn_.not_ge (lower.trans (upper.trans bound))

structure Pass (I : Inputs) (d : Bool) (p : Point) (L left right : List Point) (y b : Point) : Prop
    extends Change I d p L left (y::right) where
  high : y∈I.side d
  low : left.getLast?=some b
  base : b∈I.side (!d)
  chord : Ceiling (I.side (!d)) y (some b)

namespace Pass

variable (e : Pass I d p L left right y b)
include e

theorem away : p∉I.side (!d) := fun h => distinct e.off e.legal.present h rfl

theorem window : Region.Window I d left right p y :=
  ⟨e.cut,e.high,by simpa [e.low] using e.base⟩

theorem mixed_ : b∈BridgeCode.mixed I left.getLast? p := by
  rw [Option.mem_def,mixed_iff,Tangent.same_side e.off e.legal.present]
  exact ⟨e.low,fun h => distinct e.off h e.base rfl⟩

theorem unmarked (m : Hidden I d z) (h : Guard I d u) (near : Band I d u z)
    (own : x∈I.side (!d)) (cap : Ceiling (I.side (!d)) u (some x)) (lt : z.1<x.1) :
    ¬Band I d p u := by
  intro same
  have low := across e.cut e.window.initial (same.trans near) _ e.low
  have min_ := e.window.minimum h.1 same
  rcases min_.eq_or_lt with eq|gt
  · obtain rfl : u=p := h.1.same ⟨e.legal.present,e.legal.exposed⟩ eq.symm
    exact Phase.first e.ok e.cut e.window.initial m near own cap lt
  have high := e.window.prev.2.2.2 _ (mem_upperChain.mp h.1.2) gt
  rcases high.eq_or_lt with eq|after
  · have eq' : u=y := h.1.same ⟨e.high,mem_upperChain.mpr e.window.prev.2.1⟩ eq.symm
    rw [eq'] at cap
    exact low.not_ge (beyond e.ok e.chord e.base m.1 own cap lt)
  exact h.2 ⟨p,y,⟨e.legal.present,e.legal.exposed⟩,⟨e.high,mem_upperChain.mpr e.window.prev.2.1⟩,
    e.window.prev.2.2.1,after,same,(e.window.pair e.away).symm.trans same⟩

theorem band (near : Band I d u z) : Band target_ d u z := by
  intro a wall
  have old : a∈I.visible := by
    by_contra no
    have hit : Chord I d p left (y::right) := ⟨y,rfl,e.high,b,e.mixed_,e.chord⟩
    obtain ⟨_,_,_,one⟩ := hit.solo e.off e.legal.present e.cut e.legal e.now
    exact one a (List.mem_filter.mpr ⟨wall.2,decide_eq_true no⟩) wall.1
  exact near a ⟨by rw [←Solo.other_after I d p L];exact wall.1,old⟩

theorem outer_sub : Phase.outer target_ d⊆Phase.outer I d := by
  intro z hz
  obtain ⟨m,n⟩ := mem_released.mp hz
  have prior := m.before e.legal e.away
  refine mem_released.mpr ⟨prior,?_⟩
  rintro ⟨u,x,vis,near,own,cap,lt⟩
  have ne : u≠p := by
    rintro rfl
    exact Phase.first e.ok e.cut e.window.initial prior near own cap lt
  exact n ⟨u,x,⟨keep_side vis.1 ne,e.legal.survivors vis.2 ne⟩,e.band near,
    (by rw [Solo.other_after];exact own),cap.keep e.legal,lt⟩

end Pass

end Zig.Bypass

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
