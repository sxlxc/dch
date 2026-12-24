module

public import DCH.Merger.Machine.ScanPivotNativeBoundaryZone
import Mathlib.Tactic

/-! A side can retain a reserve for a whole band after the opposite endpoint of a bridge is removed. -/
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

inductive Position
  | regular (o : Spot)
  | saved (y : Point)

abbrev Marks := Bool → Position

def mark : Position → Spot
  | .regular o => o
  | .saved y => .vertex y

def stock (I : Inputs) (d : Bool) (y : Point) :=
  800*(I.side (!d)).length+620*(FreshZone I d y).card+150

def credit (I : Inputs) (f : Mate) (wallet : Wallet) (d : Bool) : Position → ℕ
  | .regular o => Handoff.reserve I f wallet d o
  | .saved y => stock I d y

def total (I : Inputs) (f : Mate) (wallet : Wallet) (a : Marks) :=
  credit I f wallet true (a true)+credit I f wallet false (a false)

def Match (wallet : Wallet) (a : Marks) := ∀d,Matches wallet d (mark (a d))

def cold : Marks := fun _ => .regular .start

variable {o c o' c' : Position} {a₀ a₁ : Marks}

theorem split (d : Bool) : total I f wallet a₀=
    credit I f wallet d (a₀ d)+credit I f wallet (!d) (a₀ (!d)) := by
  cases d
  · exact Nat.add_comm _ _
  · rfl

theorem initial : total I f wallet cold=1420*(I.left.length+I.right.length) := by
  simp [total,cold,credit,Handoff.reserve,Anchor.potential,Anchor.saved,Inputs.side]
  omega

theorem restart_cost (ok : I.Legal) (off : exclusive I) (valid : Relay.Valid I wallet)
    (m : Matches wallet d (mark o)) :
    Handoff.reserve I f wallet d (mark o)≤credit I f wallet d o := by
  cases o with
  | regular => exact le_rfl
  | saved y =>
    obtain ⟨x,hit⟩ := m.held y rfl
    have fee := restart ok off valid hit
    simp only [mark,Handoff.reserve,Handoff.compatible hit,reduceCtorEq,↓reduceIte,credit,stock,
      Back.reserveAt,Bool.false_eq_true]
    omega

theorem off_shift {a b : Spot} (step : Shift a b) (ok : I.Legal) :
    Handoff.reserve I f wallet d b≤Handoff.reserve I f wallet d a := by
  have fee := step.cheaper (d:=d) (f:=revive f wallet d) ok
  cases step with
  | keep => exact le_rfl
  | drop =>
    simp only [Handoff.reserve,reduceCtorEq,↓reduceIte]
    omega
  | finish => simp [Handoff.reserve,Anchor.potential]

end Zig.Boundary

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
