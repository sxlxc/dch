module

public import DCH.Merger.Machine.ScanPivotNativeHandoffModes
import Mathlib.Tactic

/-! Each side has a remaining reserve for its last arbitrary request, charged at creation and when names enter the packet. -/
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

namespace Zig.Handoff
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

variable {o o' : Spot} {a₀ a₁ : PositionPair}

def reserve (I : Inputs) (f : Mate) (wallet : Wallet) (d : Bool) (o : Spot) :=
  Anchor.potential I (revive f wallet d) d o + if o=.done then 0 else 180*(I.side (!d)).length

def total (I : Inputs) (f : Mate) (wallet : Wallet) (a : PositionPair) :=
  reserve I f wallet true (a true)+reserve I f wallet false (a false)

theorem split (d : Bool) : total I f wallet a₀=
    reserve I f wallet d (a₀ d)+reserve I f wallet (!d) (a₀ (!d)) := by
  cases d
  · exact Nat.add_comm _ _
  · rfl

theorem cap : total I f wallet a₀≤1420*(I.left.length+I.right.length) := by
  have one (d : Bool) : reserve I f wallet d (a₀ d)≤1420*(I.side (!d)).length := by
    have h := Anchor.cap (I:=I) (f:=revive f wallet d) (o:=a₀ d) (d:=d)
    unfold reserve
    split <;> omega
  unfold total
  rw [Nat.mul_add]
  exact Nat.add_le_add (one _) (one _)

theorem finish_all (r : Receipt I d p L f wallet F new_ k j skipped)
    (ok : I.Legal) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (active : o≠.done) :
    180*k+150*j+320*skipped.length+reserve target_ F new_ d .done≤reserve I f wallet d o := by
  obtain ⟨probe,upper,nd,part,_⟩ := r.bound ok old valid legal away dis
  have lower := List.Nodup.length_le_of_subset nd part
  simp only [reserve,Anchor.potential,active,↓reduceIte]
  omega

theorem pay (level : o'≠.done → o≠.done) {a b : ℕ}
    (fee : a+Anchor.potential target_ (revive F new_ d) d o'≤
      Anchor.potential I (revive f wallet d) d o+b) :
    a+reserve target_ F new_ d o'≤reserve I f wallet d o+b := by
  unfold reserve
  rw [Solo.other_after]
  split
  · omega
  · next h => rw [ite_eq_right (level h)];omega

theorem hold (level : o'≠.done → o≠.done)
    (fee : Anchor.potential target_ (revive F new_ (!d)) (!d) o'≤
      Anchor.potential I (revive f wallet (!d)) (!d) o+450+1240*L.length) :
    reserve target_ F new_ (!d) o'≤reserve I f wallet (!d) o+450+1420*L.length := by
  have len := (Anchor.other_cost (I:=I) (d:=d) (p:=p) (L:=L) (b:=p)).1
  unfold reserve
  split
  · omega
  · next h => rw [ite_eq_right (level h)];omega

end Zig.Handoff

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
