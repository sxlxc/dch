module

public import DCH.Merger.Machine.ScanPivotNativeStrideJourney
public import DCH.Merger.Machine.ScanPivotNativeHotGuide
import Mathlib.Tactic

/-! A predecessor search for a guard to the left may start at the old tangent. By convexity, no point past that tangent can improve the minimum slope. -/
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

namespace Zig.Back
open March Memo Trim Glide Region Anchor Relay
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

theorem later (hx : x∈I.side g) (cap : Ceiling (I.side g) u (some x))
    (vy : y∈I.visible) (vu : u∈I.visible) (step : y.1<u.1)
    (hz : z∈I.side g) (low : x.1<z.1) (high : z.1<y.1) :
    edgeSlope x y<edgeSlope z y := by
  have xy := low.trans high
  have line := upperVertex_slopes (mem_upperChain.mp vy)
    (Tangent.side_subset _ _ (List.mem_toFinset.mpr hx))
    (upperVertices_subset _ (mem_upperChain.mp vu)) xy step
  have rise : edgeSlope x u<edgeSlope x y := by
    rw [←dual_lt_right cap.1,dual_eq_slope xy,dual_lt_right step]
    exact line
  have bound := (dual_eq_slope cap.1).le.trans
    (cap.2 _ (subset_upperClosure _ (List.mem_toFinset.mpr hz)))
  rw [dual_le_right low] at bound
  rw [←dual_lt_left high,←dual_eq_slope xy,dual_lt_right low]
  exact bound.trans_lt rise

theorem cutoff (h : Head I g u P) (ok : I.Legal)
    (vy : y∈I.visible) (vu : u∈I.visible) (lt : y.1<u.1)
    (hz : z∈I.side g) (high : z.1<y.1) (out : z∉P) :
    ∃x∈P,x.1<z.1 ∧ edgeSlope x y<edgeSlope z y := by
  have cap := h.cap
  cases last : P.getLast? with
  | none =>
    rw [last] at cap
    exact False.elim ((high.trans lt).not_ge
      (cap _ (subset_upperClosure _ (List.mem_toFinset.mpr hz))))
  | some x =>
    rw [last] at cap
    have hx := List.mem_of_getLast? last
    obtain ⟨tail,eq⟩ := h.part
    have ord := (BaseChain.of_canonical (ok.side_canonical g)).increasing
    have mem : z∈tail := (List.mem_append.mp (eq ▸ hz)).resolve_left out
    rw [eq] at ord
    have low := (List.pairwise_append.mp ord).2.2 _ hx _ mem
    exact ⟨x,hx,low,later (h.members hx) cap vy vu lt hz low high⟩

theorem extend (h : Head I g u P) (ok : I.Legal)
    (vy : y∈I.visible) (vu : u∈I.visible) (lt : y.1<u.1)
    (best : Best P y edge) : Best (I.side g) y edge := by
  cases edge with
  | none =>
    intro z hz
    by_contra! high
    have out : z∉P := fun m => high.not_ge (best z m)
    obtain ⟨_,hx,low,_⟩ := cutoff h ok vy vu lt hz high out
    exact (low.trans high).not_ge (best _ hx)
  | some x =>
    refine ⟨h.members best.1,best.2.1,?_⟩
    intro z hz high
    by_cases m : z∈P
    · exact best.2.2 _ m high
    obtain ⟨_,hx,low,less⟩ := cutoff h ok vy vu lt hz high m
    exact (best.2.2 _ hx (low.trans high)).trans less.le

theorem complete (h : Head I g u P) (ok : I.Legal)
    (vy : y∈I.visible) (vu : u∈I.visible) (lt : y.1<u.1)
    (path : Retreat I arc right g Q y P R skipped) : Head I g y R := by
  obtain ⟨tail,eq⟩ := h.part
  exact ⟨⟨skipped.reverse++tail,by rw [eq,path.best.1,List.append_assoc]⟩,
    (extend h ok vy vu lt path.best.2).support vy⟩

end Zig.Back

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
