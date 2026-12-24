module

public import DCH.Merger.Machine.ScanPivotNativeTrimSlab
import Mathlib.Tactic

/-! If the old right guard belongs to the edited source, it is the source successor of the pivot. Otherwise the search may enter at that successor, bypassing the entire unchanged source suffix. -/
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

namespace Zig.Trim
open March
variable {x y z q : Point} {edge barrier : Option Point} {P Q seen skipped U V : List Point} {t : Local}

theorem right_neighbor (ok : I.Legal) (legal : LegalReplace I d p L) (cut : Tie.Cut I d p L U V)
    (before : I.visible=left++p::y::right) (here : y∈(target_).side d) : V.head?=some y := by
  have sight : y∈I.visible := before ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have old := Tie.existed legal sight here
  have adjacent : Adjacent (upperVertices I.points) p y :=
    (prev_iff (show I.visible=(left++[p])++y::right by simpa using before)).mp (by simp)
  have pair := adjacent_persists adjacent (upperClosure_mono (Tangent.side_subset I d))
    (List.mem_toFinset.mpr legal.present) (List.mem_toFinset.mpr old)
  have inc := (BaseChain.of_canonical (ok.side_canonical d)).increasing
  rw [cut.old] at inc old
  rcases List.mem_append.mp old with past|inside
  · exact False.elim (adjacent.2.2.1.not_gt ((List.pairwise_append.mp inc).2.2 _ past _ List.mem_cons_self))
  rcases List.mem_cons.mp inside with eq|later
  · exact False.elim (adjacent.2.2.1.ne' (congrArg Prod.fst eq))
  cases V with
  | nil => contradiction
  | cons x xs =>
    rcases List.mem_cons.mp later with eq|seen
    · rw [eq];rfl
    have h : x∈upperVertices (I.side d).toFinset :=
      mem_upperChain.mp (by rw [←ok.side_canonical,cut.old];simp)
    have next := (List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1)
    exact False.elim (((List.pairwise_cons.mp next.2).1 _ seen).not_ge
      (pair.2.2.2 _ h (next.1 x List.mem_cons_self)))

theorem bound_y (ok : I.Legal) (legal : LegalReplace I d p L) (cut : Tie.Cut I d p L U V)
    (before : I.visible=left++p::right)
    (seen : y∈fresh_++right.head?.toList) (here : y∈(target_).side d) :
    y∈slab U L V := by
  rcases List.mem_append.mp seen with now|last
  · exact slab_visible ok legal cut now here
  obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp (Option.mem_toList.mp last)
  subst right
  exact List.mem_append_right _ (Option.mem_toList.mpr (right_neighbor ok legal cut before here))

theorem last_ge (member : x∈U) (inc : U.Pairwise fun a b => a.1<b.1) :
    ∃z,U.getLast?=some z ∧ x.1≤z.1 := by
  cases U using List.reverseRecOn with
  | nil => contradiction
  | append_singleton xs z =>
    refine ⟨z,by simp,?_⟩
    rcases List.mem_append.mp member with m|last
    · exact ((List.pairwise_append.mp inc).2.2 _ m _ List.mem_cons_self).le
    · rw [List.mem_singleton.mp last]

theorem before_subset (ok : J.Legal) (cut : ∃tail,J.side d=Q++y::tail)
    (split : J.side d=U++L++V) (mem : y∈L) :
    Q⊆U++L ∧ U⊆Q := by
  obtain ⟨tail,eq⟩ := cut
  have inc := (BaseChain.of_canonical (ok.side_canonical d)).increasing
  have ord := inc
  rw [eq] at inc
  rw [split] at ord
  constructor
  · intro z hz
    have here : z∈J.side d := eq ▸ List.mem_append_left _ hz
    rw [split] at here
    rcases List.mem_append.mp here with inside|out
    · exact inside
    · exact False.elim (((List.pairwise_append.mp inc).2.2 _ hz _ List.mem_cons_self).not_gt
        ((List.pairwise_append.mp ord).2.2 _ (List.mem_append_right _ mem) _ out))
  · intro z hz
    have lt : z.1<y.1 := (List.pairwise_append.mp (List.pairwise_append.mp ord).1).2.2 _ hz _ mem
    have here : z∈J.side d := split ▸ List.mem_append_left _ (List.mem_append_left _ hz)
    rw [eq] at here
    rcases List.mem_append.mp here with in_|later
    · exact in_
    rcases List.mem_cons.mp later with same|after
    · exact False.elim (lt.ne (congrArg Prod.fst same))
    · exact False.elim (lt.not_gt ((List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 _ after))

end Zig.Trim

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
