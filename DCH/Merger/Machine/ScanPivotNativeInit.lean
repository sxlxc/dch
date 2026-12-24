module

public import DCH.Merger.Machine.ScanPivotNativeExposed
public import DCH.Machine.Untouched
import Mathlib.Tactic

/-! Initialize public links and incoming bridges directly on the raw creation packet in ten registers. The two stages reuse a temporary register and keep the directory in register nine. -/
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

namespace Init

def first : File 192 10 where
  image j := match j.val with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 18 | 5 => 5
    | 6 => 19 | 7 => 33 | 8 => 34 | _ => 9
  code j := match j.val with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 18 => 4 | 5 => 5
    | 19 => 6 | 33 => 7 | 34 => 8 | _ => 9
  inverse := by intro i;fin_cases i <;> rfl

def second : File 192 10 where
  image j := match j.val with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 18 | 5 => 5
    | 6 => 19 | 7 => 33 | 8 => 35 | _ => 9
  code j := match j.val with
    | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 18 => 4 | 5 => 5
    | 19 => 6 | 33 => 7 | 35 => 8 | _ => 9
  inverse := by intro i;fin_cases i <;> rfl

def firstLoop := Routine.seq 5 (clearGuards.code 5) sew

theorem fit_left : Fits first firstLoop := by unfold Fits;decide +kernel
theorem fit_right : Fits second setIncoming := by unfold Fits;decide +kernel

def wide (f : File 192 10) (s : Local) : Mem := ⟨s.reg ∘ f.code,s.heap⟩

theorem shrink_wide (f : File 192 10) (s : Local) : select f (wide f s)=s := by
  obtain ⟨r,h⟩ := s
  refine congrArg (fun t => Store.mk t h) ?_
  funext j
  exact congrArg r (f.inverse j)

def boot : Routine 10 9 :=
  .seq 0 (narrow first firstLoop) (narrow second setIncoming)

theorem preserves {t : Local} {k p : ℕ} (run : boot.Runs s t k p) : t.reg 9=s.reg 9 := by
  obtain ⟨_,_,trace⟩ := run
  exact trace_reg (M:=boot.machine) 9 trace (by decide +kernel)

theorem forms {P : Routine R F} {ids as_ : List ℕ} {t : Word}
    (ns : Nodes SharedHandle.Creation.program h t ids as_) : Nodes (interface P) h t ids as_ := by
  induction ns with
  | nil => exact .nil
  | cons at_ val _ ih => exact .cons at_ val ih

end Init

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
