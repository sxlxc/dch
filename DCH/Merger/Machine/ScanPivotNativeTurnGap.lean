module

public import DCH.Merger.Machine.ScanPivotNativeTurnAccounting
import Mathlib.Tactic

/-! Losing an isolated point and exposing at most one of its own source leaves every other active interval untouched. -/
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

namespace Zig.Turn
open March Memo Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point}

open Region Glide
variable {u v : Point}

structure Gap (I : Inputs) (d : Bool) (p : Point) (L left right : List Point) : Prop where
  cut : I.visible=left++p::right
  initial : ∀a∈left.getLast?, a∈I.side (!d)
  final_ : ∀a∈right.head?, a∈I.side (!d)
  gone : p∉L
  legal : LegalReplace I d p L
  missing : p∉(I.replace d p L).points
  away : p∉I.side (!d)
  off : exclusive I

namespace Gap

variable (e : Gap I d p L left right)
include e

theorem near (m : u∈fresh_) : Band I d p u := by
  have now : (target_).visible=left++fresh_++right :=
    JoinDelete.chain_splice e.missing e.legal.union_shrinks
      (fun _ n ne => retains_input (upperVertices_subset _ (mem_vertexFinset.mp n)) ne) e.cut
  have ord := upperChain_increasing (target_).points
  change List.Pairwise _ (target_).visible at ord
  rw [now] at ord
  have prev := upperChain_increasing I.points
  change List.Pairwise _ I.visible at prev
  rw [e.cut] at prev
  intro b prior
  have mem := prior.2
  rw [e.cut] at mem
  rcases List.mem_append.mp mem with start_|rest
  · exact iff_of_true ((List.pairwise_append.mp prev).2.2 _ start_ _ List.mem_cons_self)
      ((List.pairwise_append.mp (List.pairwise_append.mp ord).1).2.2 _ start_ _ m)
  rcases List.mem_cons.mp rest with rfl|later
  · exact False.elim (e.away prior.1)
  exact iff_of_false ((List.pairwise_cons.mp (List.pairwise_append.mp prev).2.1).1 _ later).not_gt
    ((List.pairwise_append.mp ord).2.2 _ (List.mem_append_right _ m) _ later).not_gt

theorem solo (m : Public I d u) (group : Band I d p u) : u=p := by
  have inc := upperChain_increasing I.points
  change List.Pairwise _ I.visible at inc
  have mem := m.2
  rw [e.cut] at inc mem
  rcases List.mem_append.mp mem with old|rest
  · obtain ⟨x,at_,le⟩ := Trim.last_ge old (List.pairwise_append.mp inc).1
    have wall : Barrier I d x := ⟨e.initial _ at_,mem_upperChain.mpr ((prev_iff e.cut).mp at_).1⟩
    exact False.elim (le.not_gt ((group _ wall).mp ((prev_iff e.cut).mp at_).2.2.1))
  rcases List.mem_cons.mp rest with eq|later
  · exact eq
  obtain ⟨x,Q,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem later)
  have wall : Barrier I d x := ⟨e.final_ _ rfl,by simp [e.cut]⟩
  have part := List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1
  have hi : x.1<u.1 := by
    rcases List.mem_cons.mp later with rfl|high
    · exact False.elim (distinct e.off m.1 wall.1 rfl)
    · exact (List.pairwise_cons.mp part.2).1 _ high
  exact False.elim ((part.1 _ List.mem_cons_self).asymm ((group _ wall).mpr hi))

theorem iff_fresh (m : Public target_ d u) : Band I d p u ↔ u∈fresh_ := by
  refine ⟨fun group => List.mem_filter.mpr ⟨m.2,decide_eq_true ?_⟩,e.near⟩
  intro old
  have eq := e.solo ⟨Tie.existed e.legal old m.1,old⟩ group
  subst u
  exact e.missing (upperVertices_subset _ (mem_upperChain.mp m.2))

theorem previous (m : Public target_ d u) (away : ¬Band I d p u) : Public I d u := by
  have old : u∈I.visible := by
    by_contra no
    exact away (e.near (List.mem_filter.mpr ⟨m.2,decide_eq_true no⟩))
  exact ⟨Tie.existed e.legal old m.1,old⟩

theorem nested (single : Single I d p L) : exposed target_ d⊆exposed I d := by
  intro z hz
  obtain ⟨own,hidden,u,v,a,b,lt,first,second⟩ := is_needed hz
  rw [Solo.other_after] at own
  have ga := first.was e.legal e.away
  have gb := second.was e.legal e.away
  have far : ¬Band I d p z := by
    intro same
    have eq := single _ ((e.iff_fresh a).mp (same.trans ga.symm)) a.1 _
      ((e.iff_fresh b).mp (same.trans gb.symm)) b.1
    exact lt.ne (congrArg Prod.fst eq)
  exact Needed.mem ⟨own,fun m => hidden (e.legal.survivors m (fun eq => e.away (eq ▸ own))),_,_,
    e.previous a (fun near_ => far (near_.trans ga)),e.previous b (fun near_ => far (near_.trans gb)),
    lt,ga,gb⟩

end Gap

end Zig.Turn

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
