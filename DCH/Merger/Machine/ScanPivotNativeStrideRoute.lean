module

public import DCH.Merger.Machine.ScanPivotNativeStrideResume
import Mathlib.Tactic

/-! Charge a jump after an arbitrary cold start or a surviving bridge. The side test and old incoming edge jointly exclude uncharged leaps. -/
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

def Origin (I : Inputs) (d : Bool) (left : List Point) (y : Point) : Spot → Prop
  | .start => True
  | .vertex u => u.1≤y.1
  | .across b => (∀z∈I.side (!d),b.1≤z.1) ∨ ∃q∈left.getLast?,q∈I.side (!d) ∧ b.1≤q.1
  | .done => False

theorem Receipt.branch (path : Receipt I d p L f wallet F new_ j skipped)
    (cut : I.visible=left++p::y::right) :
    Relay.Receipt I d p L f wallet F new_ j skipped ∨ Jump I d left p wallet ∧ y∈I.side d := by
  obtain ⟨_,_,_,_,_,eq,mv,saved,plan,rfl⟩ := path
  obtain ⟨rfl,rfl⟩ := same_position cut eq
  cases mv with
  | regular _ move => exact .inl ⟨_,_,_,_,_,cut,move,saved,plan,rfl⟩
  | @leap u x z R j at_ side nil_ hit lt =>
    obtain rfl : y=z := Option.some.inj at_
    exact .inr ⟨⟨nil_,_,_,hit,lt⟩,side⟩

theorem Receipt.initial (path : Receipt I d p L f wallet F new_ j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (cut : I.visible=left++p::y::right) (h : Swing.Eligible I d p L y) :
    Tracked new_ d (.vertex y) ∧
      150*j+320*skipped.length+Anchor.potential target_ (revive F new_ d) d (.vertex y)≤
        Anchor.potential I (revive f wallet d) d .start+470 := by
  rcases path.branch cut with plan|⟨⟨_,u,x,hit,lt⟩,_⟩
  · exact plan.direct ready old valid legal away dis (.edit cut h (.inl trivial))
  have step := (advance_guard cut (show y∈(y::right).head? from rfl)).2
  obtain ⟨held,bound⟩ := path.resume ready old valid legal away dis cut h hit (lt.trans step).le
  have cap := Anchor.cap (I:=I) (f:=revive f wallet d) (d:=d) (o:=.vertex u)
  rw [show Anchor.potential I (revive f wallet d) d .start=1240*(I.side (!d)).length by
    simp [Anchor.potential,Anchor.saved]; omega]
  exact ⟨held,by omega⟩

theorem Receipt.regular (path : Receipt I d p L f wallet F new_ j skipped)
    (hp : p∈I.side d) (off : exclusive I) (cut : I.visible=left++p::y::right)
    (last : b∈left.getLast?) (opp : b∈I.side (!d)) :
    Relay.Receipt I d p L f wallet F new_ j skipped := by
  have mixed_ : BridgeCode.mixed I left.getLast? p=some b :=
    (mixed_iff _ _ _ _).mpr ⟨last,by rw [Tangent.same_side off hp];exact fun m => distinct off m opp rfl⟩
  exact (path.branch cut).resolve_right (fun h => by rw [h.1.1] at mixed_;contradiction)

theorem Receipt.arrival (path : Receipt I d p L f wallet F new_ j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (cut : I.visible=left++p::y::right) (h : Swing.Eligible I d p L y)
    (held : Tracked wallet d o) (pass : Origin I d left y o) :
    Tracked new_ d (.vertex y) ∧
      150*j+320*skipped.length+Anchor.potential target_ (revive F new_ d) d (.vertex y)≤
        Anchor.potential I (revive f wallet d) d o+470 := by
  cases o with
  | start => exact path.initial ready old valid legal away dis cut h
  | done => exact False.elim pass
  | vertex u =>
    obtain ⟨_,hit⟩ := held u rfl
    exact path.resume ready old valid legal away dis cut h hit pass
  | across b =>
    rcases pass with all_|⟨q,low,own,le⟩
    · rw [all_ahead ready.legal all_]
      exact path.initial ready old valid legal away dis cut h
    · have plan := path.regular legal.present (was_exclusive away dis) cut low own
      exact plan.direct ready old valid legal away dis (.edit cut h (.inl ⟨_,low,own,le⟩))

end Zig.Stride

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
