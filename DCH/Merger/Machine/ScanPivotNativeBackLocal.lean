module

public import DCH.Merger.Machine.ScanPivotNativeBackCover
import Mathlib.Tactic

/-! Arbitrary nonempty packets and edit orders on shared-contact interiors. These conditions involve only the represented chains before an edit. A direct charge also covers short opposing chains. -/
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

namespace Zig.Back
open March Memo Trim Glide Region Anchor Relay
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

open History
variable {before after : History.State} {jobs : List Request} {time peak k : ℕ}
  {mode : Directions} {e : Request}

def Ahead (I : Inputs) (d : Bool) (p : Point) :=
  (∃y,Next I d p y) ∧ ∀u∈I.side d,∀z∈I.side (!d),u.1≤z.1

theorem Ahead.travel (h : Ahead I d p) (valid : Relay.Valid I wallet) :
    ∃y,Travel mode (guards wallet) I d p L y := by
  obtain ⟨⟨y,own,left,right,cut⟩,all_⟩ := h
  refine ⟨y,⟨own,_,_,cut⟩,.inr ⟨own,_,_,cut,.inr (.inl (.inl ?_))⟩,?_⟩
  · rw [Solo.other_after]
    exact fun z hz lt => False.elim (lt.not_ge (all_ y own z hz))
  · intro u hit
    obtain ⟨⟨v,x⟩,link,eq⟩ := Option.map_eq_some_iff.mp hit
    have low : u∈I.side d := eq ▸ (valid _ _ _ link).1.1
    exact Or.inr (Or.inl ⟨all_right (all_ _ low),all_right (all_ _ own)⟩)

def LocalEdit (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  Interior I d p ∨ Ahead I d p ∨
    (∃y,Next I d p y) ∧ (I.side (!d)).length≤1+L.length+(I.report (I.replace d p L)).length

theorem local_bound (call : Invoked D h dir l r before e after s t i f wallet F new_ k j skipped)
    (pass : LocalEdit before.input e.side e.point e.packet) :
    clock e before.input k j skipped+potential after.input new_ mode≤
      potential before.input wallet mode+4655*e.units before.input := by
  rcases pass with interior|ahead|⟨⟨y,next⟩,small⟩
  · obtain ⟨_,step⟩ := interior.travel (mode:=mode) (L:=e.packet) call.ready
    exact (invoked call step).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)
  · obtain ⟨_,step⟩ := ahead.travel (mode:=mode) (L:=e.packet) call.ready
    exact (invoked call step).2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _)
  obtain ⟨_,_,ready,_⟩ := call.old.ordinary.resident.1.expose
  have idle := call.receipt.passive (g:=mode (!e.side)) ready.legal call.ready call.eligible.edit
    call.eligible.away call.eligible.exclusive next
  have active : work (e.next before.input) new_ e.side (mode e.side)≤
      650*(before.input.side (!e.side)).length := by
    obtain ⟨hi,left,right,cut⟩ := next
    obtain ⟨_,_,M,_,_,_,_,_,_,_,eq,_,saved,_,_⟩ := call.receipt
    obtain ⟨rfl,rfl⟩ := same_position cut eq
    cases saved with
    | end_ no => exact False.elim (no ⟨_,rfl,hi⟩)
    | @next z x at_ own hit le =>
      have id : guards (renew M e.side z x) e.side=some z := by simp [guards,renew]
      unfold work
      rw [id,Request.next,←Solo.other_after before.input e.side e.point e.packet]
      exact reserve_cap
  obtain ⟨backward,forward,nd,sub,_⟩ := call.bound
  have length_ := List.Nodup.length_le_of_subset nd sub
  rw [call.update,Back.split e.side,Back.split (I:=before.input) e.side,clock,Request.units]
  simp only [Request.output,Request.next] at active ⊢
  omega

end Zig.Back

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
