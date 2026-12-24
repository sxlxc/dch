module

public import DCH.Merger.Machine.ScanPivotNativeReboundPaid
import Mathlib.Tactic

/-! Pausing at the last edited candidate retains the unused reserve on both sides. Either input can resume later from its retained boundary. -/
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

namespace Zig.Rebound
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

open Boundary
variable {a₀ a₁ : Marks}

def pauseAll (a : Marks) : Marks := fun g => .regular (pause (a g))

def Motion (I : Inputs) (d : Bool) (p : Point) (L : List Point) (a b : Marks) :=
  Boundary.Motion I d p L a b ∨ Special I d p L ∧ b=pauseAll a

def potential (I : Inputs) (f : Mate) (wallet : Wallet) (a : Marks) :=
  2*Boundary.total I f wallet a

theorem pause_live (a : Marks) : Match empty (pauseAll a) :=
  fun g => parked_matches (pause_step (a g)).2.1 rfl

theorem pause_cost (ok : I.Legal) (off : exclusive I) (valid : Relay.Valid I wallet)
    (held : Match wallet a₀) :
    Boundary.total target_ F empty (pauseAll a₀)≤Boundary.total I f wallet a₀+1420*L.length := by
  obtain ⟨step,parked,_⟩ := pause_step (a₀ d)
  have old := restart_cost (f:=f) ok off valid (held d)
  have a := off_shift (d:=d) (f:=f) (wallet:=wallet) step ok
  have active : Boundary.credit target_ F empty d (pauseAll a₀ d)≤Boundary.credit I f wallet d (a₀ d) := by
    rw [pauseAll,Boundary.credit,parked_equal (f:=f) (wallet:=wallet) parked]
    omega
  obtain ⟨drop,idle,_⟩ := pause_step (a₀ (!d))
  have prior := restart_cost (f:=f) ok off valid (held (!d))
  have b := off_shift (d:=!d) (f:=f) (wallet:=wallet) drop ok
  have len := (Anchor.other_cost (I:=I) (d:=d) (p:=p) (L:=L) (b:=p)).1
  have fee := Anchor.idle (p:=p) (L:=L) (I:=I) (d:=d) (f:=revive f wallet (!d))
    (F:=revive F empty (!d)) idle
  have charge_ : Boundary.credit target_ F empty (!d) (pauseAll a₀ (!d))≤
      Boundary.credit I f wallet (!d) (a₀ (!d))+1420*L.length := by
    rw [pauseAll,Boundary.credit]
    unfold Handoff.reserve at b prior ⊢
    by_cases e : pause (a₀ (!d))=.done <;> simp only [e,↓reduceIte] at b fee ⊢ <;> omega
  rw [Boundary.split d,Boundary.split (I:=I) d]
  omega

theorem combined (path : Handoff.Receipt I d p L f wallet F new_ k j skipped)
    (ready : Ready a I dir l r A B es) (law : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (live : Match wallet a₀) (pass : Motion I d p L a₀ a₁) :
    Match new_ a₁ ∧
    180*k+150*j+500*charge (Special I d p L) skipped+potential target_ F new_ a₁≤
      potential I f wallet a₀+3520+2840*L.length := by
  unfold potential
  rcases pass with normal|⟨signal_,rfl⟩
  · have le : charge (Special I d p L) skipped≤skipped.length := by unfold charge;split <;> omega
    obtain ⟨held,fee⟩ := Boundary.combined path ready law valid legal away dis live normal
    exact ⟨held,by omega⟩
  obtain ⟨rfl,rfl,rfl⟩ := signal_.free path away dis
  have cost := pause_cost (f:=f) (d:=d) (F:=F) (p:=p) (L:=L) ready.legal (was_exclusive away dis) valid live
  exact ⟨pause_live _,by simp only [charge,signal_,↓reduceIte];omega⟩

end Zig.Rebound

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
