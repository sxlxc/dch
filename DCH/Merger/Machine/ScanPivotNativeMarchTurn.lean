module

public import DCH.Merger.Machine.ScanPivotNativeClipCall
import Mathlib.Tactic

/-! Geometry for a mixed bridge walk. Left candidates are rejected when a supporting line from either their predecessor or the old guard hides them. Right candidates use strict slope order, breaking collinearity in favor of the leftmost endpoint. -/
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

namespace March
variable {x y z a q : Point} {P : List Point}

def Good (edge prev : Option Point) (x y : Point) : Prop :=
  x.1<y.1 ∧ (∀a∈edge,Tangent.test y x a) ∧ (∀z∈prev,Scan.strictTurn z x y)

def Beats (x q y : Point) : Prop :=
  if q.1<x.1 then ¬Scan.strictTurn q x y else Scan.strictTurn x q y

theorem turn {U : Finset Point} (seen : x∈upperVertices U) (lo : a∈U) (hi : y∈U)
    (left : a.1<x.1) (right : x.1<y.1) : Scan.strictTurn a x y :=
  (div_lt_div_iff₀ (sub_pos.mpr right) (sub_pos.mpr left)).mp (upperVertex_slopes seen lo hi left right)

theorem line {U : Finset Point} (adj : Adjacent (upperVertices U) a y) (hx : x∈U) :
    ¬Scan.strictTurn a x y := by
  have below := upperEdge_support adj x (subset_upperClosure _ hx)
  have weak : (x.2-a.2)*(y.1-a.1)≤(y.2-a.2)*(x.1-a.1) := by
    unfold edgeHeight edgeSlope at below
    rw [←sub_le_iff_le_add',div_mul_eq_mul_div] at below
    exact (le_div_iff₀ (sub_pos.mpr adj.2.2.1)).mp below
  unfold Scan.strictTurn
  linarith

theorem winner {U : Finset Point} (adj : Adjacent (upperVertices U) q y)
    (hx : x∈U) (ne : x≠q) : Beats x q y := by
  unfold Beats
  split
  · exact line adj hx
  · rename_i low
    obtain he|lt := (not_lt.mp low).eq_or_lt
    · have above := (upperVertex_iff_slopes.mp adj.1).2.1 _ hx he ne
      unfold Scan.strictTurn
      rw [he,sub_self,mul_zero]
      exact mul_pos (sub_pos.mpr above) (sub_pos.mpr adj.2.2.1)
    · exact turn adj.1 hx (upperVertices_subset _ adj.2.1) lt adj.2.2.1

theorem stop {U : Finset Point} (adj : Adjacent (upperVertices U) x y) (hq : q∈U) :
    ¬Beats x q y := by
  unfold Beats
  split
  · rename_i low
    exact not_not.mpr (turn adj.1 hq (upperVertices_subset _ adj.2.1) low adj.2.2.1)
  · exact line adj hq

theorem cross (az : a.1<z.1) (zx : z.1<x.1) (xy : x.1<y.1)
    (prev : Scan.strictTurn a z x) (last : Scan.strictTurn z x y) :
    Scan.strictTurn a x y := by
  have one : edgeSlope x y<edgeSlope z x :=
    (div_lt_div_iff₀ (sub_pos.mpr xy) (sub_pos.mpr zx)).mpr last
  have two : edgeSlope z x<edgeSlope a z :=
    (div_lt_div_iff₀ (sub_pos.mpr zx) (sub_pos.mpr az)).mpr prev
  have three : edgeSlope x y<edgeSlope a x := by
    apply (lt_div_iff₀ (sub_pos.mpr (az.trans zx))).mpr
    have h₁ := (lt_div_iff₀ (sub_pos.mpr zx)).mp one
    have h₂ := (lt_div_iff₀ (sub_pos.mpr az)).mp (one.trans two)
    linarith
  exact (div_lt_div_iff₀ (sub_pos.mpr xy) (sub_pos.mpr (az.trans zx))).mp three

theorem not_last (ok : J.Legal) (edge : Adjacent (upperVertices J.points) a y)
    (src : ∀q∈P++[x],q∈J.side d) (ord : (P++[x]).Pairwise fun u v => u.1<v.1)
    (ha : a∈P) (good : Good left.getLast? P.getLast? x y) : False := by
  obtain ⟨ps,eq⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast (List.ne_nil_of_mem ha))
  generalize P.getLast _=z at eq
  have prior : P.getLast?=some z := by simp [eq]
  have prev := good.2.2 _ prior
  have mx := src x (by simp)
  have blocked := line edge (Tangent.side_subset J d (List.mem_toFinset.mpr mx))
  have hz : z∈P := List.mem_of_getLast? prior
  have zx : z.1<x.1 := (List.pairwise_append.mp ord).2.2 _ hz _ List.mem_cons_self
  apply blocked
  by_cases same : z=a
  · exact same ▸ prev
  have az : a.1<z.1 := by
    have inc := (List.pairwise_append.mp ord).1
    rw [eq] at inc ha
    rcases List.mem_append.mp ha with earlier|last
    · exact (List.pairwise_append.mp inc).2.2 _ earlier _ List.mem_cons_self
    · exact False.elim (same (List.mem_singleton.mp last).symm)
  have seen : z∈upperVertices (J.side d).toFinset := by
    apply mem_upperChain.mp
    rw [←ok.side_canonical]
    exact src _ (List.mem_append_left _ hz)
  exact cross az zx good.1 (turn seen (List.mem_toFinset.mpr (src _ (List.mem_append_left _ ha)))
    (List.mem_toFinset.mpr mx) az zx) prev

end March

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
