module

public import DCH.Merger.Machine.ScanPivotNativeBoundaryTrail
import Mathlib.Tactic

/-! A request with an opposite or absent right endpoint and no exposed same-side output pays neither probe nor skip fees. -/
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

def Edge (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  (∃left right,I.visible=left++p::right ∧ ¬Same I d right) ∧ Pure I d p L

theorem pure_back (path : Back.Receipt I d p L f wallet F new_ k j skipped)
    (legal : LegalReplace I d p L) (edge_ : Edge I d p L) :
    k=0 ∧ j=0 ∧ skipped=[] := by
  obtain ⟨⟨left,right,cut,no⟩,single⟩ := edge_
  obtain ⟨rfl,rfl,plan⟩ := Handoff.clear path cut no
  obtain ⟨_,_,M,j₁,j₂,pos,mv,_,step,rfl⟩ := plan
  obtain ⟨rfl,rfl⟩ := same_position cut pos
  have j₁_ : j₁=0 := by
    cases mv with
    | leap at_ side => exact (no ⟨_,at_,side⟩).elim
    | regular _ act =>
      cases act with
      | glide at_ side => exact (no ⟨_,at_,side⟩).elim
      | still => rfl
  simp only [j₁_,zero_add,true_and]
  rcases step with ⟨_,_,j_,sk⟩|⟨_,U,V,P,Q,view,eq,body⟩
  · exact ⟨j_,sk⟩
  obtain ⟨rfl,rfl⟩ := same_position cut eq
  refine pure_survey body single ?_
  intro z mem m
  exact no ⟨z,mem,Tie.existed legal (advance_guard cut mem).1 m⟩

theorem free (path : Handoff.Receipt I d p L f wallet F new_ k j skipped)
    (legal : LegalReplace I d p L) (edge_ : Edge I d p L) :
    k=0 ∧ j=0 ∧ skipped=[] := by
  cases path with
  | regular _ _ step | exit _ step _ => exact pure_back step legal edge_

theorem pure_of_visible (exposed : I.side d⊆I.visible)
    (hidden : ∀q∈L,q∉I.report target_) : Pure I d p L := by
  intro q fresh own
  rw [Solo.side_after] at own
  rcases List.mem_append.mp (Anchor.splice_bounds.2 own) with prior|new_
  · exact (of_decide_eq_true (List.mem_filter.mp fresh).2) (exposed prior)
  · exact hidden _ new_ fresh

end Zig.Boundary

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
