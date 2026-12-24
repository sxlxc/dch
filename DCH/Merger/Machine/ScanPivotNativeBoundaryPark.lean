module

public import DCH.Merger.Machine.ScanPivotNativeBoundaryTransfer
import Mathlib.Tactic

/-! Without an active guard signal or same-side output, both retained positions may stay parked for later use. -/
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

def pause (o : Position) : Spot :=
  match mark o with
  | .vertex b => .across b
  | s => s

theorem pause_step (o : Position) : Shift (mark o) (pause o) ∧ Parked (pause o) ∧
    (mark o≠.done → pause o≠.done) := by
  unfold pause
  cases mark o with
  | start | across | done => exact ⟨.keep,fun _ e => (by cases e),id⟩
  | vertex => exact ⟨.drop,fun _ e => (by cases e),fun _ e => by cases e⟩

theorem wait (rc : Handoff.Receipt I d p L f wallet F new_ k j skipped)
    (ok : I.Legal) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (cut : I.visible=left++p::right) (no : ¬Same I d right) (off : ¬Trigger I d left right)
    (active : Matches wallet d (mark o)) (idle : Matches wallet (!d) (mark c))
    (single : Pure I d p L) :
    Bill I d p L f wallet F new_ k j skipped o c (.regular (pause o)) (.regular (pause c)) := by
  have prior := was_exclusive away dis
  have path := rc.regular_of prior cut off
  obtain ⟨rfl,_,_⟩ := Handoff.clear path cut no
  obtain ⟨rfl,rfl,rfl⟩ := pure_back path legal ⟨⟨_,_,cut,no⟩,single⟩
  obtain ⟨a,b,_⟩ := pause_step o
  obtain ⟨u,v,_⟩ := pause_step c
  refine convert ⟨parked_matches b rfl,parked_matches v rfl,?_,?_⟩ ok prior valid active idle
  · rw [parked_equal (f:=f) (wallet:=wallet) b]
    have fee := off_shift (d:=d) (f:=f) (wallet:=wallet) a ok
    simp only [List.length_nil]
    omega
  · have fee := Anchor.idle (p:=p) (L:=L) (I:=I) (d:=d) (f:=revive f wallet (!d))
      (F:=revive F empty (!d)) v
    have old := u.cheaper (d:=!d) (f:=revive f wallet (!d)) ok
    refine Handoff.hold ?_ (by omega)
    intro live before
    exact live (by rw [pause,before])

end Zig.Boundary

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
