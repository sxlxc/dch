module

public import DCH.Merger.Machine.ScanPivotNativeBoundarySequence
import Mathlib.Tactic

/-! The public chain between a same-source left guard and the last bridge exhausts every candidate except possibly a collinear endpoint. -/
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

namespace Zig.Rebound
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

theorem one (site : Slice J left arc right g P Q y)
    (tag : Stop J arc P Q barrier) (mark : Q.getLast?=barrier) : arc⊆J.side g := by
  intro z hz
  have vis : z∈J.visible :=
    site.cut ▸ List.mem_append_left _ (List.mem_append_right _ hz)
  rcases Swing.side_or (d:=g) vis with here|other
  · exact here
  have m := site.own_before hz other
  obtain ⟨tail,eq⟩ := site.own
  have ord := (BaseChain.of_canonical (site.ok.side_canonical (!g))).increasing
  rw [eq] at ord
  obtain ⟨a,last,le⟩ := Trim.last_ge m (List.pairwise_append.mp ord).1
  have own : a∈J.side (!g) := eq ▸ List.mem_append_left _ (List.mem_of_getLast? last)
  exact False.elim (le.not_gt ((tag _ (mark.symm.trans last)).2 z hz _ own other))

theorem overlap (site : Slice J left arc right g P Q y)
    (single : arc⊆J.side g) (low : left.getLast?=some b) (owned : b∈J.side g)
    (best : Head J g y (R++[x])) (m : z∈R) (lt : b.1<z.1) : z∈arc := by
  cases arc using List.reverseRecOn with
  | nil =>
    have cut := site.cut
    rw [List.append_nil] at cut
    exact False.elim (lt.not_ge (skip_under site.ok best ((prev_iff cut).mp low) owned m))
  | append_singleton arc q =>
    have high : q∈J.side g := single (by simp)
    have le := skip_under site.ok best ((prev_iff site.cut).mp (by simp)) high m
    rcases le.eq_or_lt with e|strict
    · have same : z=q := upperVertex_x_injective
        (Region.member site.ok (best.members (List.mem_append_left _ m))) (Region.member site.ok high) e
      simp [same]
    exact List.mem_append_left _ (Region.fills site.ok
      (show J.visible=left++arc++q::y::right by simpa using site.cut)
      (fun _ h => Option.some.inj (low.symm.trans h) ▸ owned)
      (fun _ h => single (List.mem_append_left _ h)) high
      (best.members (List.mem_append_left _ m))
      (fun _ h => Option.some.inj (low.symm.trans h) ▸ lt) strict)

theorem lower (site : Slice J left arc right g P Q y) (low : left.getLast?=some b)
    (owned : b∈J.side g) : Lower (J.side g) y b := by
  have inc := upperChain_increasing J.points
  change List.Pairwise _ J.visible at inc
  rw [site.cut] at inc
  have lt : b.1<y.1 := (List.pairwise_append.mp inc).2.2 _
    (List.mem_append_left _ (List.mem_of_getLast? low)) _ List.mem_cons_self
  refine ⟨owned,lt,?_⟩
  intro z hz zb
  have slope := upperVertex_slopes (mem_upperChain.mp (site.bound low))
    (Tangent.side_subset _ _ (List.mem_toFinset.mpr hz))
    (upperVertices_subset _ (mem_upperChain.mp site.visible)) zb lt
  rw [←dual_le_left (zb.trans lt),←dual_eq_slope lt,dual_le_left zb]
  exact slope.le

end Zig.Rebound

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
