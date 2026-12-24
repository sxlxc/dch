module

public import DCH.Merger.Machine.ScanPivotNativeAnchorSequence
import Mathlib.Tactic

/-! The guard and boundary allowances telescope across entire runs. An arbitrary last instruction can consume the terminal allowance. -/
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

namespace Zig.Anchor
open March Memo Glide
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

open History
variable {before after : History.State} {jobs : List Request} {time peak : ℕ} {e : Request} {x y : Spot}

theorem Invoked.billed (call : Invoked D h dir l r before e after s t i f F j skipped)
    (enter : Passage before.input e.side e.point e.packet x y) :
    clock e before.input j skipped+potential after.input F e.side y≤
      potential before.input f e.side x+3071*e.units before.input := by
  obtain ⟨_,_,ready,_⟩ := call.old.ordinary.resident.1.expose
  have fee := call.receipt.paid ready call.old.law call.eligible.edit call.eligible.away
    call.eligible.exclusive enter
  rw [call.update,clock,Request.units,Request.next]
  omega

def Procession (d : Bool) : Spot → Inputs → List Request → Spot → Prop
  | x,_,[],y => x=y
  | x,I,e::es,y => ∃z,e.side=d ∧ Passage I d e.point e.packet x z ∧
      Procession d z (e.next I) es y

theorem Executes.billed (run : Executes D h dir l r before f jobs after F time peak j skipped)
    (h : Procession d x before.input jobs y) :
    time+potential after.input F d y≤potential before.input f d x+3071*units before.input jobs := by
  induction run generalizing x with
  | nil => obtain rfl : x=y := h;simp [units]
  | cons head _ ih =>
    obtain ⟨z,rfl,enter,rest⟩ := h
    have fee := head.billed enter
    rw [←head.update] at rest
    have later := ih rest
    rw [units,←head.update]
    omega


end Zig.Anchor

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
