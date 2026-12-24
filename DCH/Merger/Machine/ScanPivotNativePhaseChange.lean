module

public import DCH.Merger.Machine.ScanPivotNativePhaseAccounting
import Mathlib.Tactic

/-! Relative order against a surviving hidden entry is unchanged when a new barrier replaces the pivot. -/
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

structure Change (I : Inputs) (d : Bool) (p : Point) (L left right : List Point) : Prop where
  cut : I.visible=left++p::right
  now : (I.replace d p L).visible=left++I.report (I.replace d p L)++right
  gone : p∉L
  legal : LegalReplace I d p L
  ok : I.Legal
  dis : exclusive (I.replace d p L)
  off : exclusive I

theorem before_ (cut : I.visible=left++p::right)
    (vis : x∈I.visible) (ne : x≠p) : x∈left ∨ x∈right := by
  rw [cut] at vis
  exact (List.mem_append.mp vis).imp_right (fun h => (List.mem_cons.mp h).resolve_left ne)

theorem cmp (ord : (P++Q).Pairwise (fun a b => a.1<b.1)) (a : u∈P) (b : v∈Q) :
    u.1<v.1 := (List.pairwise_append.mp ord).2.2 _ a _ b

theorem head_le (ord : P.Pairwise (fun a b => a.1<b.1)) (a : u∈P.head?) (b : v∈P) :
    u=v ∨ u.1<v.1 := by
  obtain ⟨P,rfl⟩ := List.head?_eq_some_iff.mp a
  rcases List.mem_cons.mp b with rfl|later
  · exact Or.inl rfl
  · exact Or.inr ((List.pairwise_cons.mp ord).1 _ later)


namespace Change

variable (e : Change I d p L left right)
include e

theorem public_order (m : Public I (!d) u) (new_ : x∈fresh_) :
    x.1<u.1 ↔ p.1<u.1 := by
  have ne := Ne.symm (distinct e.off e.legal.present m.1)
  have old := upperChain_increasing I.points
  change List.Pairwise _ I.visible at old
  rw [e.cut] at old
  have ord := upperChain_increasing (target_).points
  change List.Pairwise _ (target_).visible at ord
  rw [e.now] at ord
  rcases before_ e.cut m.2 ne with lo|hi
  · exact iff_of_false (cmp (List.pairwise_append.mp ord).1 lo new_).not_gt
      (cmp old lo List.mem_cons_self).not_gt
  · exact iff_of_true (cmp ord (List.mem_append_right _ new_) hi)
      ((List.pairwise_cons.mp (List.pairwise_append.mp old).2.1).1 _ hi)

theorem hidden_order (old : Hidden I (!d) z) (stay : Hidden target_ (!d) z)
    (new_ : x∈fresh_) (own : x∈(target_).side d) :
    x.1<z.1 ↔ p.1<z.1 := by
  have diff : x≠z := fun eq => stay.2 (eq ▸ (List.mem_filter.mp new_).1)
  have ne : z≠p := fun eq => old.2 (eq ▸ e.legal.exposed)
  obtain ⟨U,V,piece⟩ := Tie.split e.ok e.legal e.gone
  have mem := old.1
  rw [Bool.not_not,piece.old] at mem
  have slab_ := slab_visible e.ok e.legal piece new_ own
  have before := (BaseChain.of_canonical (e.ok.side_canonical d)).increasing
  have after := (BaseChain.of_canonical (e.legal.result.side_canonical d)).increasing
  rw [piece.old] at before
  rw [piece.after] at after
  rw [slab] at slab_
  rcases List.mem_append.mp mem with prior|later
  · refine iff_of_false ?_ (cmp before prior List.mem_cons_self).not_gt
    rcases List.mem_append.mp slab_ with earlier|end_
    · rcases List.mem_append.mp earlier with last|packet
      · obtain ⟨a,at_,le⟩ := last_ge prior (List.pairwise_append.mp before).1
        obtain rfl : a=x := Option.some.inj (at_.symm.trans (Option.mem_toList.mp last))
        exact le.not_gt
      · exact (cmp (List.pairwise_append.mp after).1 prior packet).not_gt
    · exact (cmp after (List.mem_append_left _ prior) (List.mem_of_mem_head? (Option.mem_toList.mp end_))).not_gt
  · have v := (List.mem_cons.mp later).resolve_left ne
    refine iff_of_true ?_ ((List.pairwise_cons.mp (List.pairwise_append.mp before).2.1).1 _ v)
    rcases List.mem_append.mp slab_ with earlier|end_
    · apply cmp after _ v
      exact List.mem_append.mpr ((List.mem_append.mp earlier).imp_left
        (fun h => List.mem_of_mem_getLast? (Option.mem_toList.mp h)))
    · exact (head_le (List.pairwise_append.mp after).2.1 (Option.mem_toList.mp end_) v).resolve_left diff

end Change

end Zig.Phase

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
