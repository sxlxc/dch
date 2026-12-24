module

public import DCH.Merger.Machine.ScanPivotNativeBoundaryHandoff
import Mathlib.Tactic

/-! If no same-side vertex is reported, releasing the exposed endpoint need not move the active boundary. -/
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

variable {v' : Spot}

inductive Depart (I : Inputs) (d : Bool) (p : Point) (L left : List Point) (y : Point)
    (o : Position) : Spot → Prop
  | advance (move : Stride.Origin I d left y (mark o)) : Depart I d p L left y o (.across y)
  | retain {a : Spot} (quiet : Pure I d p L) (step : Shift (mark o) a) (parked : Parked a) :
      Depart I d p L left y o a

theorem parked_matches (pass : Parked v') (none_ : new_ d=none) : Matches new_ d v' := by
  cases v' with
  | start | across => exact none_
  | done => trivial
  | vertex => exact (pass _ rfl).elim

theorem parked_equal (pass : Parked v') :
    Handoff.reserve target_ F new_ d v'=Handoff.reserve I f wallet d v' := by
  cases v' with
  | vertex => exact (pass _ rfl).elim
  | start | done | across =>
    simp [Handoff.reserve,Anchor.potential,Anchor.saved,remaining,Solo.other_after]

theorem leave (path : Back.Receipt I d p L f wallet F empty k j skipped)
    (ready : Ready a I dir l r A B es) (law : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (cut : I.visible=left++p::y::right) (high : y∈I.side (!d))
    (held : Matches wallet d (mark o)) (none_ : new_ d=none)
    (go : Depart I d p L left y o v') :
    Matches new_ d v' ∧
      180*k+150*j+320*skipped.length+Handoff.reserve target_ F new_ d v'≤
      credit I f wallet d o+1310 := by
  have off := was_exclusive away dis
  have prev := restart_cost (f:=f) ready.legal off valid held
  have no : ¬Same I d (y::right) := by
    rintro ⟨z,at_,own⟩
    exact distinct off own high (Option.some.inj at_).symm
  cases go with
  | advance move =>
    obtain ⟨_,rfl,plan⟩ := Handoff.clear path cut no
    have fee := (plan.leave ready law valid legal away dis cut high held.held move).2
    have live : mark o≠.done := by
      intro eq
      rw [eq] at move
      exact move
    refine ⟨none_,?_⟩
    simp only [Handoff.reserve,Anchor.potential,Anchor.saved,reduceCtorEq,↓reduceIte,live,Solo.other_after,
      remaining] at prev fee ⊢
    omega
  | retain pure_ step park =>
    obtain ⟨rfl,rfl,rfl⟩ := pure_back path legal ⟨⟨_,_,cut,no⟩,pure_⟩
    have fee := off_shift (d:=d) (f:=f) (wallet:=wallet) step ready.legal
    refine ⟨parked_matches park none_,?_⟩
    rw [parked_equal (f:=f) (wallet:=wallet) park]
    simp only [List.length_nil]
    omega

end Zig.Boundary

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
