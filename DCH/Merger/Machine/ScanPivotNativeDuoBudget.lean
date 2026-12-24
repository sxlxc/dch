module

public import DCH.Merger.Machine.ScanPivotNativeDuoSequence
import Mathlib.Tactic

/-! Aggregate paid time and peak space across both input sides. -/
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

namespace Zig.Duo
open March Memo Trim Glide Region Anchor Relay
open Shield (Shelter Test)
open Peel (Tracked Span Allowed stock)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}
open History
open RimDelete (count packetSize count_delta report_delta visible_count)
variable {before after : History.State} {jobs : List Request} {time peak : ℕ}
theorem totals (run : Executes D h dir l r d b before f wallet u jobs after F new_ v time peak) :
    RimDelete.count after.input+jobs.length=RimDelete.count before.input+packetSize jobs ∧
    before.input.visible.length+volume before.input jobs≤
      after.input.visible.length+jobs.length+2*packetSize jobs := by
  induction run with
  | nil => simp [packetSize,volume]
  | cons head _ ih =>
    obtain ⟨_,_,ready,_⟩ := head.old.ordinary.resident.1.expose
    have delta := count_delta ready.legal head.eligible.edit
    have show_ := report_delta ready head.eligible.edit head.eligible.away
    rw [head.update] at ih
    simp only [volume,Request.volume,Request.next,Request.output,packetSize,List.length_cons] at ih ⊢
    omega

theorem space (run : Executes D h dir l r d b before f wallet u jobs after F new_ v time peak) :
    peak+before.input.visible.length≤before.heap.keys.card+RimDelete.count before.input+3*packetSize jobs := by
  have bounds := totals run
  have visible := visible_count after.input
  have maximum := run.bounds.2.2.2.2.1
  omega


theorem cost (run : Executes D h dir l r d b before f wallet u jobs after F new_ v time peak) :
    time+stock after.input d v new_ ≤ stock before.input d u wallet+
      4390*jobs.length+551*volume before.input jobs := by
  induction run with
  | nil => simp [volume]
  | cons head _ ih =>
    rw [head.update] at ih
    have fee := head.fee
    rw [volume,Request.volume,List.length_cons,clock]
    omega

theorem cap : stock I d u wallet ≤ 180*RimDelete.count I := by
  apply Nat.mul_le_mul_left _ (le_trans Back.pos_le ?_)
  cases d <;> simp [RimDelete.count,Inputs.side]

theorem paid (run : Executes D h dir l r d b before f wallet u jobs after F new_ v time peak) :
    time+stock after.input d v new_ ≤
      5121*RimDelete.count before.input+6043*packetSize jobs := by
  have bounds := totals run
  have visible := visible_count after.input
  have limit := cost run
  have initial := cap (I:=before.input) (d:=d) (u:=u) (wallet:=wallet)
  omega

end Zig.Duo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
