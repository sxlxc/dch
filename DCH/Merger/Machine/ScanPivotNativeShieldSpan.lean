module

public import DCH.Merger.Machine.ScanPivotNativeShieldTotal
import Mathlib.Tactic

/-! A retained tangent can protect a whole interval. Its endpoints stay public and its certificate is valid after an arbitrary interior replacement. -/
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

namespace Zig.Shield
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

structure Shelter (I : Inputs) (d : Bool) (b u x : Point) (wallet : Wallet) : Prop where
  left : b∈I.visible
  right : Public I d u
  lt : b.1<u.1
  hit : wallet d=some (u,x)
  line : x=u ∨ ¬Scan.strictTurn b x u

theorem below_iff (bu : b.1<u.1) (xu : x.1<u.1) :
    ¬Scan.strictTurn b x u ↔ edgeSlope b u≤edgeSlope x u := by
  rw [edgeSlope,edgeSlope,div_le_div_iff₀ (sub_pos.mpr bu) (sub_pos.mpr xu),Scan.strictTurn]
  constructor <;> intro h <;> linarith

theorem Shelter.source (shelter : Shelter I d b u x wallet) (valid : Relay.Valid I wallet)
    (off : exclusive I) (vis : q∈I.visible) (lo : b.1<q.1) (hi : q.1≤u.1) : q∈I.side d := by
  rcases hi.eq_or_lt with e|lt
  · exact (upperVertex_x_injective (mem_upperChain.mp vis)
      (mem_upperChain.mp shelter.right.2) e).symm ▸ shelter.right.1
  refine (Swing.side_or vis).resolve_right ?_
  intro other
  obtain ⟨g,own,rel⟩ := (valid _ _ _ shelter.hit).2.1
  have eq : g=(!d) := by rw [←unique_owner off own shelter.right.1];simp
  subst g
  rcases rel with ⟨_,no⟩|⟨_,cap⟩
  · exact lt.not_ge (no _ (subset_upperClosure _ (List.mem_toFinset.mpr other)))
  have low := shelter.line.resolve_left (fun e => cap.1.ne (congrArg Prod.fst e))
  have upper := (dual_le_left lt _).mp (cap.2 _ (subset_upperClosure _ (List.mem_toFinset.mpr other)))
  exact ((below_iff shelter.lt lt).mpr (((below_iff shelter.lt cap.1).mp low).trans upper))
    (turn (mem_upperChain.mp vis)
      (upperVertices_subset _ (mem_upperChain.mp shelter.left))
      (upperVertices_subset _ (mem_upperChain.mp shelter.right.2)) lo lt)

theorem Shelter.line_at (shelter : Shelter I d b u x wallet) (valid : Relay.Valid I wallet)
    (vis : q∈I.visible) (lo : b.1≤q.1) (hi : q.1<u.1) : x=u ∨ ¬Scan.strictTurn q x u := by
  rcases lo.eq_or_lt with e|lt
  · obtain rfl := upperVertex_x_injective (mem_upperChain.mp shelter.left) (mem_upperChain.mp vis) e
    exact shelter.line
  rcases shelter.line with eq|low
  · exact .inl eq
  have ray := (valid _ _ _ shelter.hit).2.1
  rcases ray.le.eq_or_lt with eq|edge_
  · exact .inl (ray.eq eq.ge)
  have bend := turn (mem_upperChain.mp vis)
    (upperVertices_subset _ (mem_upperChain.mp shelter.left))
    (upperVertices_subset _ (mem_upperChain.mp shelter.right.2)) lt hi
  have lower : edgeSlope q u≤edgeSlope b u := by
    rw [edgeSlope,edgeSlope,div_le_div_iff₀ (sub_pos.mpr hi) (sub_pos.mpr shelter.lt)]
    unfold Scan.strictTurn at bend
    linarith
  exact .inr ((below_iff hi edge_).mpr (lower.trans ((below_iff shelter.lt edge_).mp low)))

theorem Shelter.keep (shelter : Shelter I d b u x wallet) (legal : LegalReplace I d p L)
    (lo : b.1<p.1) (hi : p.1<u.1) : Shelter target_ d b u x (trim wallet d p) := by
  have h : u≠p := fun e => hi.ne' (congrArg Prod.fst e)
  exact ⟨legal.survivors shelter.left (fun e => lo.ne (congrArg Prod.fst e)),
    ⟨keep_side shelter.right.1 h,legal.survivors shelter.right.2 h⟩,shelter.lt,
    by simp [trim,shelter.hit,h],shelter.line⟩

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
