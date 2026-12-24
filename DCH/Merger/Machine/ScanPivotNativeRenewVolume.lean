module

public import DCH.Merger.Machine.ScanPivotNativeRenewSequence
import Mathlib.Tactic

/-! Peak live rows on arbitrary requests, including retained points and changes of source. -/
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

namespace Zig.Renew
open March Memo Trim Glide Region Anchor Relay
open Shield (marks Test Trace)
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}
open History
open RimDelete (count packetSize count_delta report_delta visible_count)
variable {before after : History.State} {jobs : List Request} {time peak : ℕ} {log_ : Trace}
theorem totals (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped log_) :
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

theorem space (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped log_) :
    peak+before.input.visible.length≤before.heap.keys.card+RimDelete.count before.input+3*packetSize jobs := by
  have bounds := totals run
  have visible := visible_count after.input
  have maximum := run.bounds.2.2.2.2.1
  omega

end Zig.Renew

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
