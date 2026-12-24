module

public import DCH.Merger.Machine.ScanPivotNativeBoundaryFee
import Mathlib.Tactic

/-! Two exposed neighboring locators certify the vanishing probe term. The public successor test may be at either end. -/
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

theorem pure_slab (ok : I.Legal) (legal : LegalReplace I d p L)
    (cut : Tie.Cut I d p L U V) (before : ∀q∈U.getLast?,q∈I.visible)
    (after : ∀q∈V.head?,q∈I.visible) (hidden : ∀q∈L,q∉I.report target_) :
    Pure I d p L := by
  intro q vis here
  have no : q∉I.visible := of_decide_eq_true (List.mem_filter.mp vis).2
  have sub := Trim.slab_visible ok legal cut vis here
  simp only [slab,List.mem_append,Option.mem_toList] at sub
  rcases sub with (low|packet)|high
  · exact no (before _ low)
  · exact hidden _ packet vis
  · exact no (after _ high)

theorem maximum (ok : I.Legal) (legal : LegalReplace I d p L)
    (cut : Tie.Cut I d p L U []) (before : ∀q∈U.getLast?,q∈I.visible)
    (hidden : ∀q∈L,q∉I.report target_) : Edge I d p L := by
  obtain ⟨left,right,eq⟩ := List.append_of_mem legal.exposed
  refine ⟨⟨left,right,eq,?_⟩,pure_slab ok legal cut before (by simp) hidden⟩
  rintro ⟨y,high,own⟩
  have h := (advance_guard eq high).2
  have inc := (BaseChain.of_canonical (ok.side_canonical d)).increasing
  rw [cut.old] at inc own
  rcases List.mem_append.mp own with old|last
  · exact h.not_gt ((List.pairwise_append.mp inc).2.2 _ old _ List.mem_cons_self)
  · exact h.ne' (congrArg Prod.fst (List.mem_singleton.mp last))

theorem extremal (ok : I.Legal) (legal : LegalReplace I d p [])
    (old : I.side d=U++[p]) (before : ∀q∈U.getLast?,q∈I.visible) : Edge I d p [] := by
  have inc := (BaseChain.of_canonical (ok.side_canonical d)).increasing
  rw [old] at inc
  have ne : p∉U := fun m =>
    lt_irrefl _ ((List.pairwise_append.mp inc).2.2 _ m _ List.mem_cons_self)
  have after : (I.replace d p []).side d=U++[]++[] := by
    rw [Solo.side_after,old,splice_at _ _ _ _ ne]
  exact maximum ok legal ⟨old,ne,by simp,after,by simp⟩ before (by simp)

end Zig.Boundary

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
