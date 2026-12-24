module

public import DCH.Merger.Machine.ScanPivotNativeBoundaryUnpaid
import Mathlib.Tactic

/-! The selected contact cannot lie behind an exposed blocker. A fresh-zone reserve can restore the directional rank at any time. -/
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

namespace Zig.Boundary
open March Memo Trim Glide Region Anchor Relay Handoff
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

theorem blocker (m : x∈I.side (!d)) (cap : Ceiling (I.side (!d)) y (some x))
    (hy : y∈I.visible) (own : z∈I.side (!d)) (vis : z∈I.visible) (lt : z.1<y.1) :
    z.1≤x.1 := by
  by_contra! low
  have bend := upperVertex_slopes (mem_upperChain.mp vis)
    (Tangent.side_subset I _ (List.mem_toFinset.mpr m))
    (upperVertices_subset _ (mem_upperChain.mp hy)) low lt
  have bound := cap.2 _ (subset_upperClosure _ (List.mem_toFinset.mpr own))
  have h₁ := (dual_le_right low _).mp ((dual_eq_slope cap.1).le.trans bound)
  have h₂ := (dual_le_left lt _).mp bound
  exact bend.not_ge (h₁.trans h₂)

theorem cover (ok : I.Legal) (m : x∈I.side (!d)) (cap : Ceiling (I.side (!d)) y (some x))
    (hy : y∈I.visible) : remaining I d x ⊆ insert x (FreshZone I d y) := by
  intro z hz
  obtain ⟨mem,le⟩ := Finset.mem_filter.mp hz
  rcases le.eq_or_lt with e|lt
  · have eq := upperVertex_x_injective (Region.member ok m)
      (Region.member ok (List.mem_toFinset.mp mem)) e
    exact Finset.mem_insert.mpr (.inl eq.symm)
  apply Finset.mem_insert_of_mem
  refine Finset.mem_filter.mpr ⟨mem,?_⟩
  rintro ⟨a,own,vis,lo,hi⟩
  exact lt.not_ge (lo.trans (blocker m cap hy own vis hi))

theorem restart (ok : I.Legal) (off : exclusive I) (valid : Relay.Valid I wallet)
    (hit : wallet d=some (y,x)) :
    (I.side (!d)).length-Back.pos wallet I d y ≤ (FreshZone I d y).card+1 := by
  obtain ⟨hy,⟨g,side,rel⟩,_⟩ := valid _ _ _ hit
  have eq : g=(!d) := by rw [←unique_owner off side hy.1];simp
  subst g
  rcases rel with ⟨_,cap⟩|⟨m,cap⟩
  · have sub : remaining I d y⊆FreshZone I d y := by
      intro z hz
      obtain ⟨mem,le⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨mem,?_⟩
      rintro ⟨a,_,_,low,lt⟩
      exact lt.not_ge (le.trans low)
    have zero : prefixLen (I.side (!d)) y=0 := by
      rw [prefixLen,List.length_eq_zero_iff,List.eq_nil_iff_forall_not_mem]
      intro q hit_
      obtain ⟨own,lt⟩ := List.mem_filter.mp hit_
      exact (of_decide_eq_true lt).not_ge (cap _ (subset_upperClosure _ (List.mem_toFinset.mpr own)))
    have len := remaining_size (x:=y) (d:=d) ok
    have limit := Finset.card_le_card sub
    omega
  · have limit := (Finset.card_le_card (cover ok m cap hy.2)).trans (Finset.card_insert_le _ _)
    have len := remaining_size (x:=x) (d:=d) ok
    rw [Back.pos_of hit cap.1]
    omega

end Zig.Boundary

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
