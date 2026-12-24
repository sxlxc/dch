module

public import DCH.Merger.Machine.ScanPivotNativeForwardTest
import Mathlib.Tactic

/-! Local tangent decisions follow from the old visible edge or the next visible opposing point. The chains may overlap horizontally. -/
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

namespace Zig.Forward
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

theorem winner (adj : Adjacent (upperVertices J.points) b q)
    (mem : x∈J.points) (distinct_ : x≠q) : First b x q := by
  unfold First
  split
  · exact line adj mem
  · rename_i ne
    rcases (not_lt.mp ne).eq_or_lt with eq|lt
    · have above := (upperVertex_iff_slopes.mp adj.2.1).2.1 _ mem eq.symm distinct_
      unfold Scan.strictTurn
      rw [eq,sub_self,mul_zero]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr above) (sub_pos.mpr (adj.2.2.1.trans_eq eq))
    · exact turn adj.2.1 (upperVertices_subset _ adj.1) mem adj.2.2.1 lt

theorem blocked (adj : Adjacent (upperVertices J.points) b x)
    (mem : q∈J.points) : ¬First b x q := by
  unfold First
  split
  · rename_i lt
    exact not_not.mpr (turn adj.2.1 (upperVertices_subset _ adj.1) mem adj.2.2.1 lt)
  · exact line adj mem

theorem across (bx : b.1<x.1) (xy : x.1<y.1) (yz : y.1<z.1)
    (prev : Scan.strictTurn b x y) (last : Scan.strictTurn x y z) :
    Scan.strictTurn b x z := by
  have one : edgeSlope x y<edgeSlope b x :=
    (div_lt_div_iff₀ (sub_pos.mpr xy) (sub_pos.mpr bx)).mpr prev
  have two : edgeSlope y z<edgeSlope x y :=
    (div_lt_div_iff₀ (sub_pos.mpr yz) (sub_pos.mpr xy)).mpr last
  have three : edgeSlope x z<edgeSlope b x := by
    apply (div_lt_iff₀ (sub_pos.mpr (xy.trans yz))).mpr
    have h₁ := (div_lt_iff₀ (sub_pos.mpr xy)).mp one
    have h₂ := (div_lt_iff₀ (sub_pos.mpr yz)).mp (two.trans one)
    linarith
  exact (div_lt_div_iff₀ (sub_pos.mpr (xy.trans yz)) (sub_pos.mpr bx)).mp three

theorem fails (ok : J.Legal) (adj : Adjacent (upperVertices J.points) b y)
    (cut : J.side d=P++x::Q) (later : y∈Q) : ¬Passes b x Q.head? := by
  intro h
  have inc := (BaseChain.of_canonical (ok.side_canonical d)).increasing
  rw [cut] at inc
  have mx : x∈(J.side d).toFinset := by simp [cut]
  apply line adj (Tangent.side_subset _ _ mx)
  cases Q with
  | nil => contradiction
  | cons q qs =>
    rcases List.mem_cons.mp later with rfl|rem_
    · exact h.2 _ rfl
    have visible : q∈upperVertices (J.side d).toFinset := mem_upperChain.mp
      (by rw [←ok.side_canonical,cut];simp)
    have ord := List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1
    have xy := ord.1 _ List.mem_cons_self
    have yz := (List.pairwise_cons.mp ord.2).1 _ rem_
    exact across h.1 xy yz (h.2 _ rfl)
      (turn visible mx (List.mem_toFinset.mpr (cut ▸ List.mem_append_right _ (by simp [rem_]))) xy yz)

theorem passes (ok : J.Legal) (vis : x∈J.visible) (hb : b∈J.visible) (lt : b.1<x.1)
    (cut : J.side d=P++x::Q) : Passes b x Q.head? := by
  have inc := (BaseChain.of_canonical (ok.side_canonical d)).increasing
  rw [cut] at inc
  refine ⟨lt,?_⟩
  intro z hz
  have inside := List.mem_of_mem_head? hz
  have own : z∈J.side d := cut ▸ List.mem_append_right _ (List.mem_cons_of_mem _ inside)
  exact turn (mem_upperChain.mp vis) (upperVertices_subset _ (mem_upperChain.mp hb))
    (Tangent.side_subset _ _ (List.mem_toFinset.mpr own)) lt
    ((List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 _ inside)

end Zig.Forward

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
