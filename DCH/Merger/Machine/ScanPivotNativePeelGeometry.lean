module

public import DCH.Merger.Machine.ScanPivotNativePeelSpan
import Mathlib.Tactic

/-! Shrinking the interval at its right end preserves the supporting chord. Every newly visible point at an endpoint deletion is from the opposing source. -/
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

namespace Zig.Peel
open March Memo Trim Glide Region Anchor Relay
open Shield (Shelter Test)
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

theorem Span.shorten (h : Span I d b u) (vpub : Public I d v)
    (left : b.1≤v.1) (right : v.1<u.1) (x : Point) (own : x∈I.side (!d))
    (earlier : x.1<v.1) : ¬Scan.strictTurn b x v := by
  have vb := mem_upperChain.mp h.low.2
  have vv := mem_upperChain.mp vpub.2
  have hi := upperVertices_subset _ (mem_upperChain.mp h.high.2)
  rcases left.eq_or_lt with same|before
  · obtain rfl := upperVertex_x_injective vb vv same
    unfold Scan.strictTurn;linarith
  have hx := Tangent.side_subset _ _ (List.mem_toFinset.mpr own)
  rcases lt_trichotomy x.1 b.1 with lt|eq|gt
  · have bend := turn vb hx (upperVertices_subset _ vv) lt before
    unfold Scan.strictTurn at *
    linarith
  · have inside : x.2≤b.2 := by
      by_cases he : x=b
      · simp [he]
      exact (upperVertex_column vb hx eq he).le
    unfold Scan.strictTurn
    rw [eq,sub_self,mul_zero]
    exact not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr inside)
      (sub_nonneg.mpr before.le))
  · have xy : edgeSlope b x≤edgeSlope b u := by
      have no := h.below _ own (earlier.trans right)
      rw [edgeSlope,edgeSlope,div_le_div_iff₀ (sub_pos.mpr gt) (sub_pos.mpr (before.trans right))]
      unfold Scan.strictTurn at no
      linarith
    have next : edgeSlope b u≤edgeSlope b v := by
      have bend := turn vv (upperVertices_subset _ vb) hi before right
      rw [edgeSlope,edgeSlope,div_le_div_iff₀ (sub_pos.mpr (before.trans right)) (sub_pos.mpr before)]
      unfold Scan.strictTurn at bend
      linarith
    have h₁ := xy.trans next
    rw [edgeSlope,edgeSlope,div_le_div_iff₀ (sub_pos.mpr gt) (sub_pos.mpr before)] at h₁
    unfold Scan.strictTurn
    linarith

theorem Tracked.shrink (h : Tracked I d b p wallet) (ok : I.Legal)
    (off : exclusive I) (legal : LegalReplace I d p L) (perm : Allowed I d b p L) :
    ∃v left right,I.visible=left++p::right ∧ left.getLast?=some v ∧ Public I d v ∧ v.1<p.1 ∧
      Span target_ d b v ∧ Boundary.Edge I d p L := by
  have empty := perm.2 h.last
  subst L
  obtain ⟨P,tail,cut⟩ := List.append_of_mem legal.exposed
  have inc := upperChain_increasing I.points
  change List.Pairwise _ I.visible at inc
  rw [cut] at inc
  have early : b∈P := by
    have old := h.low.2
    rw [cut] at old
    refine (List.mem_append.mp old).resolve_right ?_
    intro late
    rcases List.mem_cons.mp late with rfl|later
    · exact perm.1.false
    · exact perm.1.asymm ((List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 _ later)
  obtain ⟨v,last,le⟩ := last_ge early (List.pairwise_append.mp inc).1
  have adj := (prev_iff cut).mp last
  have before := adj.2.2.1
  have vis := mem_upperChain.mpr adj.1
  have own : v∈I.side d := by
    rcases le.eq_or_lt with eq|lt
    · exact upperVertex_x_injective (mem_upperChain.mp h.low.2) adj.1 eq ▸ h.low.1
    obtain ⟨_,guard_⟩ := h.shelter off perm.1
    exact guard_.source h.valid off vis lt before.le
  obtain ⟨U,V,view⟩ := Tie.split ok legal (by simp)
  have same := own_prev ok legal view cut
    (fun z hz => Option.some.inj (last.symm.trans hz) ▸ own)
  have none_ : V=[] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro z hz
    have ord := (BaseChain.of_canonical (ok.side_canonical d)).increasing
    rw [view.old] at ord
    exact (h.maximal ok (view.old ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hz))).not_gt
      ((List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1 _ hz)
  subst V
  have lb : b≠p := fun eq => perm.1.ne (congrArg Prod.fst eq)
  have ne : v≠p := fun eq => before.ne (congrArg Prod.fst eq)
  refine ⟨v,P,tail,cut,last,⟨own,vis⟩,before,⟨⟨keep_side h.low.1 lb,legal.survivors h.low.2 lb⟩,
    ⟨keep_side own ne,legal.survivors vis ne⟩,?_,?_⟩,?_⟩
  · simpa [view.after] using same.trans last
  · rw [Solo.other_after];exact h.toSpan.shorten ⟨own,vis⟩ le before
  · exact Boundary.extremal ok legal view.old (fun _ m =>
      Option.some.inj ((same.trans last).symm.trans m) ▸ vis)

end Zig.Peel

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
