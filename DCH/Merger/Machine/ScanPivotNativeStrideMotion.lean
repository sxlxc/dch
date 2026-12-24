module

public import DCH.Merger.Machine.ScanPivotNativeStrideIdle
import Mathlib.Tactic

/-! Monotone motion of both independent search fingers. The idle side can stay on a guard, retire it behind a bridge, or finish. -/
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

namespace Zig.Stride
open March Memo Trim Glide Region Anchor Relay
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet new_ : Wallet}

variable {o o' : Spot}

inductive Passage (I : Inputs) (d : Bool) (p : Point) (L : List Point) (o : Spot) : Spot → Prop
  | edit {left right : List Point} {y : Point}
      (cut : I.visible=left++p::y::right) (h : Swing.Eligible I d p L y)
      (from_ : Origin I d left y o) : Passage I d p L o (.vertex y)
  | leave {left right : List Point} {y : Point}
      (cut : I.visible=left++p::y::right) (own : y∈I.side (!d))
      (from_ : Origin I d left y o) : Passage I d p L o (.across y)
  | last (active : o≠.done) : Passage I d p L o .done

theorem Receipt.advance (path : Receipt I d p L f wallet F new_ j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (held : Tracked wallet d o) (pass : Passage I d p L o o') :
    Tracked new_ d o' ∧
      150*j+320*skipped.length+Anchor.potential target_ (revive F new_ d) d o'≤
        Anchor.potential I (revive f wallet d) d o+470 := by
  cases pass with
  | edit cut h from_ => exact path.arrival ready old valid legal away dis cut h held from_
  | leave cut own from_ => exact path.leave ready old valid legal away dis cut own held from_
  | last h =>
    have ⟨upper,nd,part,_⟩ := path.bound ready.legal old valid legal away dis
    have lower := List.Nodup.length_le_of_subset nd part
    refine ⟨fun _ eq => (by cases eq),?_⟩
    unfold Anchor.potential
    rw [ite_eq_left rfl,ite_eq_right h]
    omega

theorem Receipt.yield_ (path : Receipt I d p L f wallet F new_ j skipped)
    (ok : I.Legal) (valid : Relay.Valid I wallet) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) (old : Tracked wallet (!d) o)
    (pass : Yield I d p o o') :
    Tracked new_ (!d) o' ∧
      Anchor.potential target_ (revive F new_ (!d)) (!d) o'≤
        Anchor.potential I (revive f wallet (!d)) (!d) o+150+1240*L.length := by
  obtain ⟨held,rest⟩ := path.idle ok valid legal away dis (pass.1.tracked old) pass.2
  have initial := pass.1.cheaper (d:=(!d)) (f:=revive f wallet (!d)) ok
  exact ⟨held,by omega⟩

end Zig.Stride

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
