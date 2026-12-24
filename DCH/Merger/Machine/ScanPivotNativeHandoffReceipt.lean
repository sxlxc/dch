module

public import DCH.Merger.Machine.ScanPivotNativeHandoffRepair
import Mathlib.Tactic

/-! A certificate records whether the PM repaired the right endpoint and the exact contact it saved. -/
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

theorem clear (h : Back.Receipt I d p L f wallet F new_ k j skipped)
    (cut : I.visible=left++p::right) (no : ¬Same I d right) :
    new_=empty ∧ k=0 ∧ Stride.Receipt I d p L f wallet F new_ j skipped := by
  obtain ⟨_,_,M,pos,mv,path⟩ := h
  obtain ⟨rfl,rfl⟩ := Glide.same_position cut pos
  cases mv with
  | inspect a b => exact (no ⟨_,a,b⟩).elim
  | pass =>
    refine ⟨?_,rfl,path⟩
    obtain ⟨_,_,_,_,_,at_,_,res,_⟩ := path
    obtain ⟨rfl,rfl⟩ := Glide.same_position cut at_
    cases res with
    | next a b => exact (no ⟨_,a,b⟩).elim
    | end_ => rfl

inductive Receipt (I : Inputs) (d : Bool) (p : Point) (L : List Point) (f : Mate)
    (wallet : Wallet) (F : Mate) : Wallet → ℕ → ℕ → List Point → Prop
  | regular {new_ : Wallet} {k j : ℕ} {skipped left right : List Point} (cut : I.visible=left++p::right)
      (off : ¬Trigger I d left right)
      (path : Back.Receipt I d p L f wallet F new_ k j skipped) :
      Receipt I d p L f wallet F new_ k j skipped
  | exit {u y : Point} {R : List Point} {a k j : ℕ} {skipped : List Point} (h : Exit I d p u y)
      (path : Back.Receipt I d p L f wallet F empty k j skipped)
      (walk : Climb (I.replace d p L) d y u R a) :
      Receipt I d p L f wallet F (renew empty (!d) y (target R y)) k j skipped

theorem result_change {b t' : Local} (old : Compact.Result D b t dir l r A B es I d p L start loc)
    (before : b.heap=s.heap) (after : t'.heap=t.heap) (out : t'.reg 0=t.reg 0) :
    Compact.Result D s t' dir l r A B es I d p L start loc := by
  refine ⟨?_,old.stable,after ▸ old.valid,?_,?_,?_⟩
  · simpa [Store.size,before,after] using old.size
  · rw [after];exact old.output
  · rw [←before,after,out];exact old.resident
  · rw [←before,after];exact old.frame

def algorithm (d : Bool) : Routine 16 9 :=
  .seq 0 ((((gate d).code 0).bank 4).bank 2) (.branch (.equal 3 6)
    ((Back.algorithm d).bank 2)
    (.seq 0 (preserve.code 0) (.seq 0 ((Back.algorithm d).bank 2) (repair d))))

end Zig.Handoff

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
