module

public import DCH.Merger.Machine.ScanPivotNativeForwardTotal
import Mathlib.Tactic

/-! A static horizontal separation of the two source chains forces the direction and report order on every later edit. -/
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

namespace Zig.Forward
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def Apart (I : Inputs) (g : Bool) :=
  Separated (I.side g).toFinset (I.side (!g)).toFinset

theorem Apart.lt (h : Apart I g) (own : x∈I.side g) (other : y∈I.side (!g)) : x.1<y.1 :=
  h x (List.mem_toFinset.mpr own) y (List.mem_toFinset.mpr other)

theorem Apart.keep (h : Apart I g) (legal : LegalReplace I d p L) :
    Apart target_ g := by
  intro a ma b mb
  by_cases eq : g=d
  · subst g
    rw [Solo.other_after] at mb
    obtain ⟨x,mx,hi⟩ := (Overlay.closure_iff_roof.mp
      (legal.shrinking (subset_upperClosure _ ma))).1.2
    exact hi.trans_lt (h _ (upperVertices_subset _ (mem_upperChain.mp mx)) b mb)
  · obtain rfl : g=(!d) := by cases g <;> cases d <;> first |rfl|contradiction
    rw [Solo.other_after] at ma
    rw [Bool.not_not] at mb
    obtain ⟨x,mx,lo⟩ := (Overlay.closure_iff_roof.mp
      (legal.shrinking (subset_upperClosure _ mb))).1.1
    exact (h a ma x (by simpa using upperVertices_subset _ (mem_upperChain.mp mx))).trans_le lo

theorem opposite (y : Point) (hy : y∈I.visible) (ne : y∉I.side d) : y∈I.side (!d) := by
  have mem := upperVertices_subset _ (mem_upperChain.mp hy)
  rw [←side_union _ d] at mem
  exact List.mem_toFinset.mp ((Finset.mem_union.mp mem).resolve_left (fun h => ne (List.mem_toFinset.mp h)))

theorem Apart.order (sep : Apart J g) (cut : J.visible=left++W++right) :
    Split.Ordered J g W := by
  have inc := upperChain_increasing J.points
  change List.Pairwise _ J.visible at inc
  rw [cut] at inc
  have order := (List.pairwise_append.mp (List.pairwise_append.mp inc).1).2.1
  refine order.imp_of_mem ?_
  intro x y hx _ lt my
  by_contra ne
  have vis : x∈J.visible := cut ▸ List.mem_append_left _ (List.mem_append_right _ hx)
  exact lt.asymm (sep.lt my (opposite x vis ne))

theorem Apart.outer (sep : Apart I (!d)) (legal : LegalReplace I d p L)
    (cut : I.visible=left++p::right) (now : (target_).visible=left++W++right.tail)
    (closed : ¬Gate I d left right) : Split.Ordered target_ d W := by
  have high : ∀y∈right.head?,y∈I.side d := by
    intro y hy
    obtain ⟨vis,lt⟩ := Glide.advance_guard cut hy
    by_contra ne
    exact lt.asymm (sep.lt (opposite _ vis ne) (by simpa using legal.present))
  have low : ∀b∈left.getLast?,b∈I.side d := by
    intro b hb
    have vis := mem_upperChain.mpr ((prev_iff cut).mp hb).1
    by_contra ne
    exact closed ⟨⟨b,hb,opposite _ vis ne⟩,high⟩
  have inc := upperChain_increasing (target_).points
  change List.Pairwise _ (target_).visible at inc
  rw [now] at inc
  have pair := List.pairwise_append.mp (List.pairwise_append.mp inc).1
  refine pair.2.1.imp_of_mem ?_
  intro x _ hx _ _ _
  by_contra ne
  have vis : x∈(target_).visible := now ▸ List.mem_append_left _ (List.mem_append_right _ hx)
  have on := opposite _ vis ne
  rw [Solo.other_after] at on
  cases e : left.getLast? with
  | none =>
    have head_ := Publish.previous_of_cut cut
    rw [e] at head_
    have member := Tangent.side_subset I _ (List.mem_toFinset.mpr on)
    obtain ⟨⟨q,hq,le⟩,_⟩ := (Overlay.closure_iff_roof.mp (subset_upperClosure _ member)).1
    exact (sep.lt on (by simpa using legal.present)).not_ge ((head_ _ (mem_upperChain.mp hq)).trans le)
  | some b =>
    have hit := List.mem_of_getLast? e
    exact (pair.2.2 _ hit _ hx).asymm (sep.lt on (by simpa using low _ e))

end Zig.Forward

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
