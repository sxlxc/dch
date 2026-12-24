module

public import DCH.Merger.Machine.ScanPivotNativeBackTotal
import Mathlib.Tactic

/-! Inside an interval whose public neighbors use a common supporting contact, the old chord excludes all opposing candidates regardless of the replacement packet. -/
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

theorem covered (vy : y∈I.visible) (va : u∈I.visible) (last : u∈left.getLast?)
    (low : u.1<y.1) (h : Common I d u y) : Covered (I.side (!d)) left y := by
  intro z hz lt
  rcases h with ⟨_,off⟩|⟨x,hx,old,cap⟩
  · exact False.elim (lt.not_ge (off _ (subset_upperClosure _ (List.mem_toFinset.mpr hz))))
  refine ⟨_,last,?_⟩
  rintro ⟨uz,turn_⟩
  have a := upperVertex_slopes (mem_upperChain.mp va)
    (Tangent.side_subset _ _ (List.mem_toFinset.mpr hx))
    (upperVertices_subset _ (mem_upperChain.mp vy)) old.1 low
  have b : edgeSlope u y<edgeSlope x y := by
    rw [←dual_lt_left cap.1,←dual_eq_slope low,dual_lt_left old.1]
    exact a
  have c := (dual_le_left lt _).mp (cap.2 z (subset_upperClosure _ (List.mem_toFinset.mpr hz)))
  have e : edgeSlope z y<edgeSlope u y := by
    rw [←dual_lt_left low,←dual_eq_slope lt,dual_lt_left uz]
    exact (div_lt_div_iff₀ (sub_pos.mpr lt) (sub_pos.mpr uz)).mpr turn_
  exact e.not_ge (b.le.trans c)

def Interior (I : Inputs) (d : Bool) (p : Point) :=
  ∃left right y,I.visible=left++p::y::right ∧ y∈I.side d ∧
    (∃a∈left.getLast?,a∈I.side d) ∧ ∀u,Public I d u → Common I d u y

variable {mode : Directions} {k : ℕ}

theorem Interior.travel (h : Interior I d p) (valid : Relay.Valid I wallet) :
    ∃y,Travel mode (guards wallet) I d p L y := by
  obtain ⟨left,right,y,cut,high,⟨a,last,own⟩,all_⟩ := h
  have vy := advance_guard cut (show y∈(y::right).head? from rfl)
  have adj := (prev_iff cut).mp last
  have va := mem_upperChain.mpr adj.1
  have fence := covered vy.1 va last (adj.2.2.1.trans vy.2) (all_ a ⟨own,va⟩)
  refine ⟨y,⟨high,_,_,cut⟩,.inr ⟨high,_,_,cut,.inr (.inl (.inl ?_))⟩,?_⟩
  · rw [Solo.other_after];exact fence
  · intro u hit
    obtain ⟨⟨v,x⟩,link,eq⟩ := Option.map_eq_some_iff.mp hit
    exact Or.inr (all_ _ (eq ▸ (valid _ _ _ link).1))

end Zig.Back

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
