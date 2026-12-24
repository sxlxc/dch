module

public import DCH.Merger.Machine.ScanPivotNativeFinish
import Mathlib.Tactic

/-! An address used by the next source representation is either fresh or already part of the previous source. In particular the caller's borrowed record spines are not adopted by the merger. -/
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

def PrivateChange (h : Storage) (A B C E : List Cell)
    (I J : Inputs) (start loc : Point → ℕ) :=
  (∀i∈addresses C E,i∈h.keys → i∈addresses A B) ∧
  (∀q∈J.points,loc q∈h.keys → ∃z∈I.points,loc q=start z)

theorem private_change (update : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (stable : ∀q∈I.points,loc q=start q) :
    PrivateChange a.heap A B first_ second_ I target_ start loc := by
  constructor
  · intro i hi live
    have off : i∉xs.map Cell.addr := fun h => update.fresh _ h live
    have split := update.split
    cases d
    · change A=pre++old::post at split
      change i∈addresses (pre++xs++post) B at hi
      simp [addresses,split] at hi ⊢
      grind
    · change B=pre++old::post at split
      change i∈addresses A (pre++xs++post) at hi
      simp [addresses,split] at hi ⊢
      grind
  · intro q hq live
    have old : q∈I.points := by
      apply was hq
      intro hit
      rw [←update.inserts] at hit
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hit
      exact update.registered _ hc live
    exact ⟨q,old,stable _ old⟩

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
