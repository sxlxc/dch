module

public import DCH.Merger.Machine.ScanPivotNativeHandoffInvoice
import Mathlib.Tactic

/-! An isolated pivot between two opposite vertices, and an arbitrary final replacement on either side. -/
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

variable {o o' c c' : Spot}

theorem isolated (rc : Receipt I d p L f wallet F new_ k j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (cut : I.visible=left++p::right) (no : ¬Same I d right) (off : ¬Trigger I d left right)
    (active : Matches wallet d o) (idle : Matches wallet (!d) c)
    (pass : Stride.Passage I d p L o o') (parked : Parked o')
    (shift : Shift c c') (park : Parked c') :
    Invoice I d p L f wallet F new_ k j skipped o c o' c' := by
  have path := rc.regular_of (was_exclusive away dis) cut off
  obtain ⟨rfl,rfl,plan⟩ := clear path cut no
  have cost := (plan.advance ready old valid legal away dis active.held pass).2
  have bound := (plan.yield_ ready.legal valid legal away dis idle.held ⟨shift,.inl park⟩).2
  have level : o'≠.done → o≠.done := by
    intro live eq
    subst o
    cases pass with
    | edit _ _ src | leave _ _ src => exact src
    | last => exact live rfl
  have level' : c'≠.done → c≠.done := by
    intro live eq
    subst c
    cases shift <;> exact live rfl
  have none_ (o : Spot) (g : Bool) (h : Parked o) : Matches empty g o := by
    cases o with
    | start | across => rfl
    | done => trivial
    | vertex => exact (h _ rfl).elim
  exact ⟨none_ _ _ parked,none_ _ _ park,pay level (by omega),hold level' (by omega)⟩

theorem ending (rc : Receipt I d p L f wallet F new_ k j skipped)
    (ok : I.Legal) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (live : o≠.done) :
    Invoice I d p L f wallet F new_ k j skipped o c .done .done := by
  have fee := finish_all rc ok old valid legal away dis live
  exact ⟨trivial,trivial,by omega,by simp [reserve,Anchor.potential]⟩

end Zig.Handoff

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
