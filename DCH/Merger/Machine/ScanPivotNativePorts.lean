module

public import DCH.Merger.Machine.ScanPivotNativeCompact
import Mathlib.Tactic

/-! The report and stitching loops address ten registers in total. Verify their text and reuse their existing executions without a register heap. -/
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

def report : File 192 10 where
  image j := match j.val with
    | 0 => 5 | 1 => 0 | 2 => 2 | 3 => 19 | 4 => 1 | 5 => 3
    | 6 => 18 | 7 => 32 | 8 => 33 | _ => 34
  code j := match j.val with
    | 0 => 1 | 1 => 4 | 2 => 2 | 3 => 5 | 5 => 0
    | 18 => 6 | 19 => 3 | 32 => 7 | 33 => 8 | _ => 9
  inverse := by intro i;fin_cases i <;> rfl

def widen (m : Local) : Mem := ⟨m.reg ∘ report.code,m.heap⟩

theorem select_widen (m : Local) : select report (widen m)=m := by
  obtain ⟨r,h⟩ := m
  refine congrArg (fun t => Store.mk t h) ?_
  funext j
  exact congrArg r (report.inverse j)

theorem backward_fits : Fits report (backward.code 5) := by
  unfold Fits
  decide +kernel

theorem collect_fits : Fits report collectProgram := by
  unfold Fits
  decide +kernel

theorem sew_fits : Fits report sew := by
  unfold Fits
  decide +kernel

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
