module

public import DCH.Merger.Machine.ScanPivotNativeSplitTotal
import Mathlib.Tactic

/-! Geometric criteria for a one-way handoff require only the visible prefix following the retiring point. -/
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

namespace Zig.Split
open March Trim
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def Front (I : Inputs) (d : Bool) (b : Point) :=
  ∀x∈I.visible,∀y∈I.visible,b.1<x.1 → x.1<y.1 → y∈I.side d → x∈I.side d

theorem guarded (ok : I.Legal) (legal : LegalReplace I d p L) (away : p∉I.side (!d))
    (mem : b∈I.visible) (lt : b.1<p.1) (guard_ : Front target_ d b) :
    Allows I d p L := by
  intro gone left right cut
  have erased : p∉(target_).points := by
    rw [←side_union _ d,Solo.other_after]
    exact fun h => (Finset.mem_union.mp h).elim
      (fun e => Tie.erased ok legal gone (List.mem_toFinset.mp e))
      (fun e => away (List.mem_toFinset.mp e))
  have new_ : (target_).visible=left++fresh_++right :=
    JoinDelete.chain_splice erased legal.union_shrinks
      (fun _ h ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp h)) ne) cut
  have early : b∈left := by
    have inc := upperChain_increasing I.points
    change List.Pairwise _ I.visible at inc
    rw [cut] at mem inc
    refine (List.mem_append.mp mem).resolve_right ?_
    intro late
    rcases List.mem_cons.mp late with rfl|later
    · exact lt.false
    · exact lt.asymm ((List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 _ later)
  have split_ : (target_).visible=left++(fresh_++right.head?.toList)++right.tail := by
    simp only [new_,List.append_assoc,split_first]
  have inc := upperChain_increasing (target_).points
  change List.Pairwise _ (target_).visible at inc
  rw [split_] at inc
  obtain ⟨_,order,before⟩ := List.pairwise_append.mp (List.pairwise_append.mp inc).1
  have visible : fresh_++right.head?.toList ⊆ (target_).visible := by
    intro z hz
    rw [split_]
    exact List.mem_append_left _ (List.mem_append_right _ hz)
  exact order.imp_of_mem (fun {x y} hx hy less =>
    guard_ x (visible hx) y (visible hy) (before _ early _ hx) less)

theorem inside (span : Peel.Span I d b u) (ok : I.Legal) : Front I d b := by
  intro x hx y hy low high own
  by_contra no
  have alt : x∈I.side (!d) := by
    have mem := upperVertices_subset _ (mem_upperChain.mp hx)
    rw [←side_union _ d] at mem
    exact List.mem_toFinset.mp ((Finset.mem_union.mp mem).resolve_left (fun h => no (List.mem_toFinset.mp h)))
  have earlier := high.trans_le (span.maximal ok own)
  exact span.below _ alt earlier (turn (mem_upperChain.mp hx)
    (upperVertices_subset _ (mem_upperChain.mp span.low.2))
    (upperVertices_subset _ (mem_upperChain.mp span.high.2)) low earlier)

theorem beyond (span : Peel.Span I (!d) b u) (ok : I.Legal) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (high : u.1<p.1) : Allows I d p L := by
  apply guarded ok legal away span.high.2 high
  intro x hx _ _ earlier _ _
  have member := upperVertices_subset _ (mem_upperChain.mp hx)
  rw [←side_union _ d,Solo.other_after] at member
  exact List.mem_toFinset.mp ((Finset.mem_union.mp member).resolve_right
    (fun h => earlier.not_ge (span.maximal ok (List.mem_toFinset.mp h))))

end Zig.Split

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
