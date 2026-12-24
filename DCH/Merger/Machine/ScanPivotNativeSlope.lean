module

public import DCH.Merger.Machine.ScanPivotNativeEntry
import Mathlib.Tactic

/-! Backward tangent search along the right guard's source. Every passing test advances by one visible predecessor. At the new mixed edge the next candidate is on or below the supporting line, so the scan stops. -/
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

namespace Tangent

variable {g : Bool} {b q y : Point} {prev : Option Point}

def test (u v c : Point) := c.1<v.1 ∧ Scan.strictTurn c v u

def take (u : Point) (edge : Option Point) (prev : Option Point) : Option Point :=
  match edge,prev with
  | _,none => none
  | none,some v => some v
  | some c,some v => if test u v c then some v else none

theorem side_subset (J : Inputs) (g : Bool) : (J.side g).toFinset ⊆ J.points :=
  (side_union J g) ▸ Finset.subset_union_left

theorem stop (pred : Publish.Previous (upperVertices (J.side g).toFinset) b prev)
    (adj : Publish.Previous (upperVertices J.points) b left.getLast?) :
    take b left.getLast? prev=none := by
  cases prev with
  | none => simp [take]
  | some v =>
    have edge : Adjacent (upperVertices (J.side g).toFinset) v b := pred
    have mem := side_subset J _ (upperVertices_subset _ edge.1)
    cases eq : left.getLast? with
    | none =>
      rw [eq] at adj
      have eq' := Publish.Routing.resolve (I:=J) (d:=g) (p:=b) (List.mem_toFinset.mp
        (upperVertices_subset _ edge.2.1)) pred (bridge:=none) (fun q => by
          simp
          intro e
          exact (e.2.2.1.not_ge (adj _ e.1)).elim) adj
      cases eq'
    | some c =>
      rw [eq] at adj
      have below := upperEdge_support adj v (subset_upperClosure _ mem)
      have weak : (v.2-c.2)*(b.1-c.1)≤(b.2-c.2)*(v.1-c.1) := by
        unfold edgeHeight edgeSlope at below
        rw [←sub_le_iff_le_add',div_mul_eq_mul_div] at below
        exact (le_div_iff₀ (sub_pos.mpr adj.2.2.1)).mp below
      have no : ¬test b v c := by
        rintro ⟨_,turn⟩
        unfold Scan.strictTurn at turn
        linarith
      simp [take,no]

theorem same_side (dis : exclusive J) (hit : b∈J.side g) : chooseSide J b=g := by
  cases g with
  | false => simp [chooseSide,show b∈J.left from hit]
  | true =>
    have ne : b∉J.left := fun h =>
      Finset.disjoint_left.mp dis (List.mem_toFinset.mpr h) (List.mem_toFinset.mpr hit)
    simp [chooseSide,ne]

theorem advance (cut : J.visible=left++arc++[q]++b::right)
    (owned : b∈J.side g) (hq : q∈J.side g)
    (pred : Publish.Previous (upperVertices (J.side g).toFinset) b prev) :
    take b left.getLast? prev=some q ∧ prev=some q := by
  have adj : Adjacent (upperVertices J.points) q b := (prev_iff cut).mp (by simp)
  have sub := adjacent_persists adj (upperClosure_mono (side_subset J g))
    (List.mem_toFinset.mpr hq) (List.mem_toFinset.mpr owned)
  have eq := Publish.previous_unique (p:=b) (b:=some q) upperVertex_x_injective pred sub
  refine ⟨?_,eq⟩
  rw [eq]
  cases h : left.getLast? with
  | none => rfl
  | some c =>
    have hc := List.mem_of_getLast? h
    have inc := upperChain_increasing J.points
    change List.Pairwise _ J.visible at inc
    rw [cut] at inc
    have low : c.1<q.1 :=
      (List.pairwise_append.mp (List.pairwise_append.mp inc).1).2.2 c (List.mem_append_left _ hc) q (by simp)
    have vis : c∈J.visible := cut ▸ List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc))
    have slope := upperVertex_slopes adj.1 (upperVertices_subset _ (mem_upperChain.mp vis))
      (upperVertices_subset _ adj.2.1) low adj.2.2.1
    have valid : test b q c :=
      ⟨low,(div_lt_div_iff₀ (sub_pos.mpr adj.2.2.1) (sub_pos.mpr low)).mp slope⟩
    simp [take,valid]

end Tangent

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
