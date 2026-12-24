module

public import DCH.Merger.Machine.ScanPivotNativeRelayActive
import Mathlib.Tactic

/-! When a guard is abandoned, the unspent rank and barrier reserves still cover every coordinate to its right. Later calls may restart beyond an incoming bridge on either source. -/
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

theorem frontier (ok : I.Legal) : Anchor.potential I f d (.across u)≤Anchor.potential I f d (.vertex u) := by
  have bound := rank_tail (p:=u) (y:=u) (d:=d) (f:=f) ok le_rfl
  have subset : remaining I d u⊆FreshZone I d u := by
    intro z hz
    obtain ⟨m,le⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨m,?_⟩
    rintro ⟨a,_,_,low,high⟩
    exact high.not_ge (le.trans low)
  have charge := Finset.card_le_card subset
  simp only [Anchor.potential,Anchor.saved,reduceCtorEq,↓reduceIte,Swing.Both.potential,Glide.credit]
  omega

inductive Shift : Spot → Spot → Prop
  | keep {o : Spot} : Shift o o
  | drop {u : Point} : Shift (.vertex u) (.across u)
  | finish {o : Spot} : Shift o .done

theorem Shift.cheaper (h : Shift o o') (ok : I.Legal) :
    Anchor.potential I f d o'≤Anchor.potential I f d o := by
  cases h with
  | keep => exact le_rfl
  | drop => exact frontier ok
  | finish => simp [Anchor.potential]

theorem Shift.tracked (h : Shift o o') (old : Tracked wallet d o) : Tracked wallet d o' := by
  cases h with
  | keep => exact old
  | drop | finish => intro u eq;cases eq

def Advance (I : Inputs) (d : Bool) (p : Point) (L : List Point) (o o' : Spot) :=
  ∃a b,Shift o a ∧ Arrive I d p L a b ∧ Shift b o'

def Yield (I : Inputs) (d : Bool) (p : Point) (o o' : Spot) :=
  Shift o o' ∧ Standing I d p o'

theorem Receipt.advance (path : Receipt I d p L f wallet F new_ j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (pass : Advance I d p L o o') :
    Tracked new_ d o' ∧
      150*j+320*skipped.length+Anchor.potential target_ (revive F new_ d) d o'≤
        Anchor.potential I (revive f wallet d) d o+470 := by
  obtain ⟨a,b,first,mv,last⟩ := pass
  obtain ⟨held,direct⟩ := path.enter ready old valid legal away dis mv
  have initial := first.cheaper (d:=d) (f:=revive f wallet d) ready.legal
  have final_ := last.cheaper (d:=d) (f:=revive F new_ d) legal.result
  exact ⟨last.tracked held,by omega⟩

theorem Receipt.yield_ (path : Receipt I d p L f wallet F new_ j skipped)
    (ok : I.Legal) (valid : Valid I wallet) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) (old : Tracked wallet (!d) o)
    (pass : Yield I d p o o') :
    Tracked new_ (!d) o' ∧
      Anchor.potential target_ (revive F new_ (!d)) (!d) o'≤
        Anchor.potential I (revive f wallet (!d)) (!d) o+150+1240*L.length := by
  obtain ⟨held,rest⟩ := path.idle ok valid legal away dis (pass.1.tracked old) pass.2
  have initial := pass.1.cheaper (d:=(!d)) (f:=revive f wallet (!d)) ok
  exact ⟨held,by omega⟩

end Zig.Relay

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
