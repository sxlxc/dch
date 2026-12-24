module

public import DCH.Merger.Machine.ScanPivotNativeRegionAccounting
import Mathlib.Tactic

/-! An all-opposing output at a run boundary contains each sibling between the two visible gates. -/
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

namespace Zig.Region
open March Memo Glide
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

variable {b u v : Point}

theorem beyond_edge (ok : J.Legal) (adj : Adjacent (upperVertices J.points) b y)
    (own : b∈J.side g) (m : z∈J.side g) (h : x∈J.side g)
    (cap : Ceiling (J.side g) y (some x)) (lt : z.1<x.1) : z.1≤b.1 := by
  by_contra! gt
  have turn_ := upperVertex_slopes (member ok m) (List.mem_toFinset.mpr own)
    (List.mem_toFinset.mpr h) gt lt
  have lower := (dual_le_right gt _).mp (edge_cap adj m)
  have upper := (dual_le_left cap.1 _).mp ((dual_eq_slope adj.2.2.1).ge.trans (edge_cap adj h))
  have bound := (dual_le_left lt _).mp ((dual_eq_slope cap.1).le.trans
    (cap.2 _ (subset_upperClosure _ (List.mem_toFinset.mpr m))))
  exact turn_.not_ge (lower.trans (upper.trans bound))

theorem placed (ok : J.Legal) (cut : J.visible=left++arc++y::right)
    (start_ : ∀a∈left.getLast?,a∈J.side g) (own : arc⊆J.side g)
    (m : z∈J.side g) (low : Live left.getLast? z)
    (before : ∃a∈(left++arc).getLast?,z.1≤a.1) : z∈arc := by
  obtain ⟨a,eq,le⟩ := before
  cases arc using List.reverseRecOn with
  | nil => exact (le.not_gt (low a (by simpa using eq))).elim
  | append_singleton P q =>
    obtain rfl : q=a := Option.some.inj (by simpa using eq)
    have high : q∈J.side g := own (by simp)
    rcases le.eq_or_lt with tie|lt
    · simp [upperVertex_x_injective (member ok m) (member ok high) tie]
    · exact List.mem_append_left _ (fills ok (right:=y::right) (by simpa using cut)
        start_ (fun _ h => own (List.mem_append_left _ h)) high m low lt)

theorem close_ (ok : J.Legal) (cut : J.visible=left++arc++y::right)
    (start_ : ∀a∈left.getLast?,a∈J.side g) (own : arc⊆J.side g)
    (m : z∈J.side g) (low : Live left.getLast? z)
    (h : x∈J.side g) (cap : Ceiling (J.side g) y (some x)) (lt : z.1<x.1) :
    z∈arc := by
  apply placed ok cut start_ own m low
  cases eq : (left++arc).getLast? with
  | none =>
    have nil_ := List.getLast?_eq_none_iff.mp eq
    rw [nil_,List.nil_append] at cut
    exact (cap.1.not_ge (at_start cut h)).elim
  | some a =>
    have side : a∈J.side g := by
      cases arc using List.reverseRecOn with
      | nil => exact start_ _ (by simpa using eq)
      | append_singleton P q =>
        obtain rfl : q=a := Option.some.inj (by simpa using eq)
        exact own (by simp)
    exact ⟨a,rfl,beyond_edge ok ((prev_iff cut).mp eq) side m h cap lt⟩

end Zig.Region

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
