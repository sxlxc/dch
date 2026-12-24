module

public import DCH.Merger.Machine.ScanPivotNativeMemoProbe
import Mathlib.Tactic

/-! A failed guard comparison at the retained contact eliminates every remaining opponent. Otherwise the certified prefix suffices for all future turns in this call. -/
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

namespace Zig.Memo
open March Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool}

structure Head (J : Inputs) (g : Bool) (y : Point) (P : List Point) : Prop where
  part : ∃tail,J.side g=P++tail
  cap : Ceiling (J.side g) y P.getLast?

variable {W : List Point}

theorem Head.members (h : Head J g y P) : P⊆J.side g := by
  obtain ⟨_,eq⟩ := h.part
  exact fun _ m => eq ▸ List.mem_append_left _ m

theorem below (cut : J.visible=left++arc++y::right) (hz : z∈arc) : z.1<y.1 := by
  have ord := upperChain_increasing J.points
  change List.Pairwise _ J.visible at ord
  rw [cut] at ord
  exact (List.pairwise_append.mp ord).2.2 _ (List.mem_append_right _ hz) _ List.mem_cons_self

theorem Head.covers (h : Head J g y P) (site : Slice J left arc right g W Q y)
    (hz : z∈arc) (own : z∈J.side g) : z∈P := by
  have lt := below site.cut hz
  have vis : z∈J.visible := site.cut ▸ List.mem_append_left _ (List.mem_append_right _ hz)
  obtain ⟨tail,eq⟩ := h.part
  have hy := h.cap
  cases last : P.getLast? with
  | none =>
    rw [last] at hy
    exact False.elim (lt.not_ge (hy _ (subset_upperClosure _ (List.mem_toFinset.mpr own))))
  | some x =>
    rw [last] at hy
    have hx := List.mem_of_getLast? last
    have le := hy.excludes (h.members hx) vis own site.visible lt
    have ord := (BaseChain.of_canonical (site.ok.side_canonical g)).increasing
    rw [eq] at ord own
    exact (List.mem_append.mp own).resolve_right (fun m => le.not_gt
      ((List.pairwise_append.mp ord).2.2 _ hx _ m))

def Pass (a : Option Point) (y : Point) (P : List Point) :=
  ∀x∈P.getLast?,∀z∈a,Tangent.test y x z

theorem Head.pass (h : Head J g y P) (site : Slice J left arc right g W Q y)
    (hz : z∈arc) (own : z∈J.side g) : Pass left.getLast? y P := by
  intro x last a ha
  have cap := h.cap
  change P.getLast?=some x at last
  rw [last] at cap
  have hit := List.mem_of_getLast? last
  have lt := below site.cut hz
  have vis : z∈J.visible := site.cut ▸ List.mem_append_left _ (List.mem_append_right _ hz)
  have le := cap.excludes (h.members hit) vis own site.visible lt
  have before := site.toward hz a ha
  have av := upperVertices_subset _ (mem_upperChain.mp (site.bound ha))
  have high := turn (mem_upperChain.mp vis) av
    (upperVertices_subset _ (mem_upperChain.mp site.visible)) before lt
  have step := ((div_lt_div_iff₀ (sub_pos.mpr lt) (sub_pos.mpr before)).mpr high)
  have abs : dual y (edgeSlope z y)<dual a (edgeSlope z y) := by
    rw [←dual_eq_slope lt,dual_lt_left before]
    exact step
  have ac : a.1<x.1 := before.trans_le le
  have ay := ac.trans cap.1
  have val := (dual_le_left lt _).mp (cap.2 _ (subset_upperClosure _ (List.mem_toFinset.mpr own)))
  have goal := val.trans_lt ((dual_lt_left ay _).mp abs)
  have test := (dual_lt_left ay _).mpr goal
  rw [←dual_eq_slope cap.1,dual_lt_left ac] at test
  exact ⟨ac,(div_lt_div_iff₀ (sub_pos.mpr cap.1) (sub_pos.mpr ac)).mp test⟩

def reduced (a : Option Point) (y : Point) (P : List Point) : List Point :=
  if Pass a y P then P else []

theorem Head.slice (h : Head J g y P) (site : Slice J left arc right g W Q y) :
    Slice J left arc right g (reduced left.getLast? y P) Q y := by
  refine ⟨site.ok,site.dis,site.cut,site.own,?_,?_⟩
  · unfold reduced
    split
    · exact h.part
    · exact ⟨_,rfl⟩
  · intro z hz own
    simp only [reduced,h.pass site hz own,↓reduceIte]
    exact h.covers site hz own

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
