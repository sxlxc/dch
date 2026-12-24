module

public import DCH.Merger.Machine.ScanPivotNativeBackCall
import Mathlib.Tactic

/-! Two left supporting contacts on a convex chain can differ by only one index, including collinear ties. This bounds a reversal inside one common support region. -/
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

theorem no_middle (ok : I.Legal) (hx : x∈I.side g) (hz : z∈I.side g) (hq : q∈I.side g)
    (a : Ceiling (I.side g) y (some x)) (b : Ceiling (I.side g) y (some z))
    (low : x.1<q.1) (high : q.1<z.1) : False := by
  have vq : q∈upperVertices (I.side g).toFinset :=
    mem_upperChain.mp (by rw [←ok.side_canonical];exact hq)
  have bend := upperVertex_slopes vq (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hz) low high
  have left_ := (dual_eq_slope a.1).le.trans
    (a.2 _ (subset_upperClosure _ (List.mem_toFinset.mpr hq)))
  have right_ := (dual_eq_slope b.1).le.trans
    (b.2 _ (subset_upperClosure _ (List.mem_toFinset.mpr hq)))
  have cross := (dual_le_left b.1 _).mp (a.2 z (subset_upperClosure _ (List.mem_toFinset.mpr hz)))
  rw [dual_le_right low] at left_
  rw [dual_le_left high] at right_
  exact bend.not_ge ((left_.trans cross).trans right_)

theorem close (ok : I.Legal) (hx : x∈I.side g) (hz : z∈I.side g)
    (a : Ceiling (I.side g) y (some x)) (b : Ceiling (I.side g) y (some z)) :
    prefixLen (I.side g) z≤prefixLen (I.side g) x+1 := by
  let before := fun v : Point => (I.side g).filter (fun q => decide (q.1<v.1))
  have ord := (BaseChain.of_canonical (ok.side_canonical g)).increasing
  have nd : (I.side g).Nodup := ord.imp (fun h e => h.ne (congrArg Prod.fst e))
  have sub : (before z).toFinset⊆insert x (before x).toFinset := by
    intro q mem
    obtain ⟨hq,high⟩ := List.mem_filter.mp (List.mem_toFinset.mp mem)
    rcases lt_trichotomy q.1 x.1 with lt|eq|gt
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr
        (List.mem_filter.mpr ⟨hq,decide_eq_true lt⟩))
    · have vertex (v : Point) (h : v∈I.side g) : v∈upperVertices (I.side g).toFinset :=
        mem_upperChain.mp (by rw [←ok.side_canonical];exact h)
      exact Finset.mem_insert.mpr (.inl (upperVertex_x_injective (vertex _ hq) (vertex _ hx) eq))
    · exact False.elim (no_middle ok hx hz hq a b gt (of_decide_eq_true high))
  have fee := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  simpa only [prefixLen,before,List.toFinset_card_of_nodup (nd.filter _)] using fee

def Common (I : Inputs) (d : Bool) (u y : Point) :=
  (Ceiling (I.side (!d)) u none ∧ Ceiling (I.side (!d)) y none) ∨
    ∃z∈I.side (!d),Ceiling (I.side (!d)) u (some z) ∧ Ceiling (I.side (!d)) y (some z)

theorem Common.band (h : Common I d u y) (hu : Public I d u) (hy : Public I d y) :
    Band I d u y := by
  rcases h with ⟨a,b⟩|⟨_,own,x,z⟩
  · intro q m
    have mem := subset_upperClosure _ (List.mem_toFinset.mpr m.1)
    exact iff_of_false (not_lt.mpr (a _ mem)) (not_lt.mpr (b _ mem))
  · exact equal_contact hu hy own x z

end Zig.Back

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
