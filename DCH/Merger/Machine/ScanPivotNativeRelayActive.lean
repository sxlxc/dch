module

public import DCH.Merger.Machine.ScanPivotNativeRelayIdle
import Mathlib.Tactic

/-! Use the installed contact in the closing potential on the same prepass and Swing trace. Changing the designated guard charges only the provable rank increment. -/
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

namespace Zig.Relay
open March Memo Trim Glide Region Anchor
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet new_ : Wallet}

variable {o o' : Spot}

theorem Receipt.follow (path : Receipt I d p L f wallet F new_ j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (cut : I.visible=left++p::y::right) (h : Swing.Eligible I d p L y) :
    ∃x,new_ d=some (y,x) ∧ F y=some x := by
  obtain ⟨_,_,M,_,_,pos,mv,saved,plan,_⟩ := path
  obtain ⟨rfl,rfl⟩ := same_position cut pos
  have mid := (mv.sweep (valid.law old) ready.legal legal.present (was_exclusive away dis) cut).1
  cases saved with
  | end_ wrong => exact False.elim (wrong ⟨_,rfl,h.1⟩)
  | @next z x at_ _ hit le =>
    obtain rfl : y=z := Option.some.inj at_
    have eq := (plan.warm ready legal mid away dis h ⟨x,hit,le⟩ (Or.inl rfl)).1
    exact ⟨x,by simp [renew],eq.trans hit⟩

theorem Receipt.direct (path : Receipt I d p L f wallet F new_ j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (pass : Passage I d p L o o') :
    Tracked new_ d o' ∧
      150*j+320*skipped.length+Anchor.potential target_ (revive F new_ d) d o'≤
        Anchor.potential I (revive f wallet d) d o+470 := by
  have paid := path.anchor.paid ready (valid.law old) legal away dis pass
  cases pass with
  | last => exact ⟨fun _ eq => (by cases eq),by simpa [Anchor.potential] using paid⟩
  | leave => exact ⟨fun _ eq => (by cases eq),by simpa [Anchor.potential,Anchor.saved] using paid⟩
  | @edit P Q y cut h _ =>
    obtain ⟨x,link,hit⟩ := path.follow ready old valid legal away dis cut h
    refine ⟨?_,?_⟩
    · intro u eq
      obtain rfl := Spot.vertex.inj eq
      exact ⟨_,link⟩
    · simpa only [Anchor.potential,Anchor.saved,Swing.Both.potential,Glide.credit,rank,prior,
        hit,revive_at link] using paid

theorem Receipt.enter (path : Receipt I d p L f wallet F new_ j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (pass : Arrive I d p L o o') :
    Tracked new_ d o' ∧
      150*j+320*skipped.length+Anchor.potential target_ (revive F new_ d) d o'≤
        Anchor.potential I (revive f wallet d) d o+470 := by
  rcases pass with same|⟨b,eq,all_,go⟩
  · exact path.direct ready old valid legal away dis same
  · rw [eq,all_ahead ready.legal all_]
    exact path.direct ready old valid legal away dis go

end Zig.Relay

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
