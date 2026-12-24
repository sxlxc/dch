module

public import DCH.Merger.Machine.ScanPivotNativeBoundaryReserve
import Mathlib.Tactic

/-! Switching a saved guard either way within its band needs no new rank reserve, including when the old contact disappears. -/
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

variable {o c o' c' : Position} {a₀ a₁ : Marks}

def Return (I : Inputs) (d : Bool) (p y : Point) (c : Position) :=
  (Returning p y (mark c) ∨ ∃b,c=.saved b ∧ Band I (!d) b y) ∨
    (mark c≠.done ∧ ∀x∈I.side d,x.1≤p.1)

theorem install (h : Exit I d p u y) (ok : I.Legal) (off : exclusive I)
    (legal : LegalReplace I d p L) (valid : Relay.Valid I wallet)
    (m : Matches wallet (!d) (mark c)) (pass : Return I d p y c) :
    stock target_ (!d) y ≤ credit I f wallet (!d) c+450+1420*L.length := by
  have zone := h.available ok legal
  have len := (Anchor.other_cost (I:=I) (d:=d) (p:=p) (L:=L) (b:=u)).1
  have restrict (b : Point) (le : b.1≤p.1) :
      (FreshZone I (!d) y).card≤(remaining I (!d) b).card := by
    obtain ⟨_,_,P,Q,cut⟩ := h
    exact Finset.card_le_card (restrict_old (d:=!d) (x:=b) (b:=p)
      (show I.visible=(P++[u,p])++y::Q by simpa using cut)
      (by simpa using legal.present) (by simp) le)
  rcases pass with pass|⟨live,top⟩
  case inr =>
    have zero : FreshZone I (!d) y=∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hit
      obtain ⟨m,no⟩ := Finset.mem_filter.mp hit
      rw [Bool.not_not] at m
      exact no ⟨p,by simpa using legal.present,legal.exposed,top _ (List.mem_toFinset.mp m),h.contact.1⟩
    rw [zero,Finset.card_empty] at zone
    have minimum : 800*(I.side (!(!d))).length≤credit I f wallet (!d) c := by
      cases c with
      | saved => rw [credit,stock];omega
      | regular v =>
        have h : v≠.done := live
        simp only [credit,Handoff.reserve,Anchor.potential,h,↓reduceIte]
        omega
    rw [stock];omega
  cases c with
  | saved b =>
    have less : (FreshZone I (!d) y).card≤(FreshZone I (!d) b).card := by
      rcases pass with a|⟨z,eq,band⟩
      · exact Finset.card_le_card (Stride.subset (u:=b) (y:=y) a)
      · cases eq;rw [Back.zone_same band]
    simp only [credit,stock];omega
  | regular c =>
    have src : Returning p y c := pass.resolve_right (fun ⟨_,e,_⟩ => by cases e)
    cases c with
    | done => exact False.elim src
    | start =>
      have low : (FreshZone I (!d) y).card≤(I.side (!(!d))).length :=
        (Finset.card_le_card (Finset.filter_subset _ _)).trans (List.toFinset_card_le _)
      simp only [credit,stock,Handoff.reserve,Anchor.potential,Anchor.saved,reduceCtorEq,↓reduceIte]
      omega
    | vertex b =>
      obtain ⟨_,hit⟩ := m.held b rfl
      have prior := h.previous (f:=f) ok off legal.present valid hit src
      have small := Finset.card_le_card (Stride.subset (I:=I) (d:=!d) (u:=b) (y:=y) src)
      have tail := restrict p le_rfl
      have size := remaining_size (d:=!d) (x:=p) ok
      simp only [Bool.not_not] at size len
      simp only [credit,stock,Handoff.reserve,Anchor.potential,Anchor.saved,reduceCtorEq,↓reduceIte,
        Swing.Both.potential,Glide.credit,Bool.not_not]
      omega
    | across b =>
      have tail := restrict b src
      simp only [credit,stock,Handoff.reserve,Anchor.potential,Anchor.saved,reduceCtorEq,↓reduceIte]
      omega

end Zig.Boundary

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
