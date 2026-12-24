module

public import DCH.Merger.Machine.ScanPivotNativeBackTravel
import Mathlib.Tactic

/-! On a leftward jump the backward pass hands its exact contact to the forward program. The subsequent forward search takes zero advances, including on tied tangents. -/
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

theorem Approach.as_walk (path : Approach I d (y::right) wallet mid_ k) (own : y∈I.side d) :
    Walk I d y wallet mid_ k := by
  cases path with
  | pass no => exact False.elim (no ⟨_,rfl,own⟩)
  | @inspect z M k at_ _ walk =>
    obtain rfl : y=z := Option.some.inj at_
    exact walk

theorem Approach.other (path : Approach I d right wallet mid_ k) : mid_ (!d)=wallet (!d) := by
  cases path with
  | pass => rfl
  | inspect _ _ walk =>
    cases walk with
    | stayed => rfl
    | seek => cases d <;> simp [renew]

theorem Approach.limit (path : Approach I d right wallet mid_ k) : k≤(I.side (!d)).length := by
  cases path with
  | pass => exact Nat.zero_le _
  | inspect _ _ walk =>
    cases walk with
    | stayed => exact Nat.zero_le _
    | seek _ _ head_ path =>
      obtain ⟨_,eq⟩ := head_.part
      rw [eq,path.best.1,List.length_append,List.length_append,List.length_reverse]
      omega

theorem Walk.still (path : Walk I d y wallet mid_ k)
    (hit : wallet d=some (u,x)) (le : u.1≤y.1) : mid_=wallet ∧ k=0 := by
  cases path with
  | stayed => exact ⟨rfl,rfl⟩
  | seek hit' lt =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hit'.symm.trans hit))
    exact False.elim (lt.not_ge le)

theorem found (path : Stride.Receipt I d p L f wallet F new_ j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (cut : I.visible=left++p::y::right) (h : Swing.Eligible I d p L y) :
    Relay.Valid I new_ ∧ ∃x,new_ d=some (y,x) := by
  obtain ⟨v,link,_⟩ := path.follow ready old valid legal away dis cut h
  obtain ⟨_,_,M,_,_,pos,mv,saved,_,_⟩ := path
  have off := was_exclusive away dis
  have mid := (mv.active (valid.law old) valid ready.legal legal.present off pos).1
  exact ⟨(saved.survives valid mid off legal pos).1,_,link⟩

theorem steady (path : Stride.Receipt I d p L f wallet F new_ j skipped)
    (ok : I.Legal) (old : Law I f) (valid : Relay.Valid I wallet) (off : exclusive I)
    (hp : p∈I.side d) (cut : I.visible=left++p::y::right)
    (hi : y∈I.side d) (hit : wallet d=some (y,x)) :
    new_ d=wallet d := by
  obtain ⟨_,_,M,_,_,pos,mv,saved,_,_⟩ := path
  obtain ⟨rfl,rfl⟩ := same_position cut pos
  have id : M=revive f wallet d := by
    cases mv with
    | regular _ body =>
      have on : Memo.Active (revive f wallet d) y :=
        ⟨x,revive_at hit,(valid _ _ _ hit).2.1.le⟩
      exact (Hot.warm ok off (valid.law old) cut hp hi on body).1
    | leap _ _ _ link lt =>
      have step := (advance_guard cut (show y∈(y::right).head? from rfl)).2
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (link.symm.trans hit))
      exact False.elim (lt.not_ge step.le)
  subst M
  cases saved with
  | end_ no => exact False.elim (no ⟨_,rfl,hi⟩)
  | @next z q pos _ link _ =>
    obtain rfl : y=z := Option.some.inj pos
    have eq := Option.some.inj (link.symm.trans (revive_at hit))
    simp [renew,hit,eq]

end Zig.Back

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
