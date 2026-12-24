module

public import DCH.Merger.Machine.ScanPivotNativeBackCost
import Mathlib.Tactic

/-! A chain can run backwards within an uninterrupted public run. Reversals within one supporting region are allowed in either orientation, with both collinear ties covered. -/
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

variable {k : ℕ}

theorem descending_cost (walk : Walk I d y wallet mid_ k)
    (path : Stride.Receipt I d p L f mid_ F new_ j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (cut : I.visible=left++p::y::right) (h : Swing.Eligible I d p L y)
    (hit : wallet d=some (u,x)) (lt : y.1<u.1)
    (allowed : Permitted I d u y g) :
    180*k+150*j+320*skipped.length+reserveAt target_ new_ d y g≤reserveAt I wallet d u g+1310 := by
  have off := was_exclusive away dis
  have vy := (advance_guard cut (show y∈(y::right).head? from rfl)).1
  have mid := walk.valid valid ready.legal vy h.1
  obtain ⟨⟨v,link⟩,drop⟩ := walk.travel valid hit ready.legal vy lt
  have fee := charge path ready old mid legal away dis cut h link le_rfl
  have id := steady path ready.legal old mid off legal.present cut h.1 link
  have aligned : pos new_ I d y=pos mid_ I d y := by simp [pos,revive,id]
  have age : pos new_ target_ d y=pos new_ I d y := by simp [pos,Solo.other_after]
  have stable : Band I d u y := by
    rcases allowed with direction|c
    · cases g with
      | false => exact False.elim (lt.not_ge direction)
      | true => exact (show y.1≤u.1 ∧ Band I d u y from direction).2
    · exact c.band (valid _ _ _ hit).1 ⟨h.1,vy⟩
  have eq := zone_same stable
  unfold reserveAt
  rw [age,Solo.other_after,eq]
  cases g with
  | false =>
    have common := allowed.resolve_left (fun dir => lt.not_ge dir)
    have lower := (common.cost ready.legal off valid hit mid link).1
    simp only [Bool.false_eq_true,↓reduceIte]
    omega
  | true =>
    simp only [↓reduceIte]
    omega

theorem Receipt.direct (receipt : Receipt I d p L f wallet F new_ k j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (cut : I.visible=left++p::y::right) (h : Swing.Eligible I d p L y)
    (hit : wallet d=some (u,x)) (allowed : Permitted I d u y g) :
    (∃v,new_ d=some (y,v)) ∧
    180*k+150*j+320*skipped.length+reserveAt target_ new_ d y g≤reserveAt I wallet d u g+1310 := by
  obtain ⟨_,_,M,eq,app,path⟩ := receipt
  obtain ⟨rfl,rfl⟩ := same_position cut eq
  have mid := app.valid valid ready.legal cut
  have walk := app.as_walk h.1
  refine ⟨(found path ready old mid legal away dis cut h).2,?_⟩
  rcases le_or_gt u.1 y.1 with le|lt
  · obtain ⟨rfl,rfl⟩ := walk.still hit le
    have fee := forward_cost path ready old valid legal away dis cut h hit le allowed
    omega
  · exact descending_cost walk path ready old valid legal away dis cut h hit lt allowed

theorem reserve_cap : reserveAt I wallet d u g≤650*(I.side (!d)).length := by
  have size : (FreshZone I d u).card≤(I.side (!d)).length :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (List.toFinset_card_le _)
  have limit := pos_le (wallet:=wallet) (I:=I) (d:=d) (u:=u)
  unfold reserveAt
  split <;> omega

theorem Receipt.bound (receipt : Receipt I d p L f wallet F new_ k j skipped)
    (ok : I.Legal) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_) :
    k≤(I.side (!d)).length ∧ j≤2*(I.side (!d)).length ∧ skipped.Nodup ∧
      skipped⊆I.side (!d) ∧ ∀z∈skipped,z∉fresh_ := by
  obtain ⟨_,_,M,eq,app,path⟩ := receipt
  exact ⟨app.limit,path.bound ok old (app.valid valid ok eq) legal away dis⟩

end Zig.Back

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
