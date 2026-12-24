module

public import DCH.Merger.Machine.ScanPivotNativeGlideHistory
import Mathlib.Tactic

/-! A new bridge to the surviving right guard reaches the tangent contact, allowing one collinear tie. -/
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

namespace Zig.Glide
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

theorem edge_cap (adj : Adjacent (upperVertices J.points) x y) (m : z∈J.side g) :
    dual x (edgeSlope x y)≤dual z (edgeSlope x y) :=
  (le_edgeHeight_iff _ _ _).mp (upperEdge_support adj _ (subset_upperClosure _
    (Tangent.side_subset _ _ (List.mem_toFinset.mpr m))))

theorem skip_under (ok : J.Legal) (head_ : Head J g y (P++[q]))
    (adj : Adjacent (upperVertices J.points) x y) (own : x∈J.side g)
    (hit : z∈P) : z.1≤x.1 := by
  by_contra! gt
  have qh := head_.members (show q∈P++[q] by simp)
  have zh := head_.members (List.mem_append_left _ hit)
  have ord := (BaseChain.of_canonical (ok.side_canonical g)).increasing
  obtain ⟨tail_,cut⟩ := head_.part
  rw [cut] at ord
  have zq := (List.pairwise_append.mp (List.pairwise_append.mp ord).1).2.2 _ hit _ List.mem_cons_self
  have cap : Ceiling (J.side g) y (some q) := by simpa using head_.cap
  have mz : z∈upperVertices (J.side g).toFinset := by
    apply mem_upperChain.mp;rw [←ok.side_canonical];exact zh
  have turn_ := upperVertex_slopes mz (List.mem_toFinset.mpr own) (List.mem_toFinset.mpr qh) gt zq
  have lower := (dual_le_right gt _).mp (edge_cap adj zh)
  have upper := (dual_le_left cap.1 _).mp ((dual_eq_slope adj.2.2.1).ge.trans (edge_cap adj qh))
  have bound := (dual_le_left zq _).mp ((dual_eq_slope cap.1).le.trans
    (cap.2 _ (subset_upperClosure _ (List.mem_toFinset.mpr zh))))
  exact turn_.not_ge (lower.trans (upper.trans bound))

def Crossing (J : Inputs) (d : Bool) (y : Point) :=
  ∃q∈J.side (!d),Adjacent (upperVertices J.points) q y

def FreshZone (I : Inputs) (d : Bool) (x : Point) :=
  (I.side (!d)).toFinset.filter (fun z => ¬∃a∈I.side (!d),a∈I.visible ∧ z.1≤a.1 ∧ a.1<x.1)

theorem enters (vis : q∈I.visible) (side : q∈I.side (!d))
    (le : z.1≤q.1) (lt : q.1<y.1) : z∉FreshZone I d y := by
  intro m
  exact (Finset.mem_filter.mp m).2 ⟨_,side,vis,le,lt⟩

theorem head_boundary (ok : J.Legal) (head_ : Head J (!d) y P) (bridge : Crossing J d y)
    (hit : z∈P) (live : z∈FreshZone J d y) : P.getLast?=some z := by
  obtain ⟨a,own,adj⟩ := bridge
  cases P using List.reverseRecOn with
  | nil => contradiction
  | append_singleton P q =>
    rcases List.mem_append.mp hit with h|h
    · exact False.elim (enters (mem_upperChain.mpr adj.1)
        own (skip_under ok head_ adj own h) adj.2.2.1 live)
    · simp [List.mem_singleton.mp h]

end Zig.Glide

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
