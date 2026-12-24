module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverShape
import Mathlib.Tactic

/-! Every child of a finger covering part of a source window also covers part of that window. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
open PointerMachine FingerTree.Code BridgeCode SourceSplice Overlay ApplyShortcuts SpliceView SharedHandle SharedHandle.Alignment SharedHandle.Creation
open scoped Classical

namespace Driver
open Shadow Direct.Junction

open OracleArray OracleArray.ProbeTree.Junction
variable {X : Finset Point} {sl : Slice (SiteInput X)} {loc : Point → ℕ}
variable {xs : List ℕ} {h : Storage} {a : Ptr}

open OracleArray.ProbeTree
variable {red blue : Option Point}

open Dynamic

variable {k j u : Storage} {b : FBody} {w : Word} {n m : ℕ}

def Children (xs : List ℕ) : Shape → Prop
  | .terminal => True
  | .jump l => Covers xs l.rows
  | .fork _ _ l r => Covers xs l.rows ∧ Covers xs r.rows
  | .expand _ _ l c r => Covers xs l.rows ∧ Covers xs c.rows ∧ Covers xs r.rows

theorem children (h : Storage) (cov : Covers xs b.rows) : Children xs (shape h xs b) := by
  cases b with
  | end_ => trivial
  | @down n x =>
    cases n with
    | zero => constructor <;> intro _ m <;> cases m
    | succ _ =>
      rw [Body.rows,Block.values] at cov
      exact cov.parts
  | strip ls =>
    cases ls with
    | nil => trivial
    | cons x tail =>
      rw [Body.rows,List.flatMap_cons] at cov
      exact cov.parts
  | rise t =>
    cases t with
    | empty => trivial
    | single x =>
      simp only [Body.rows,Dynamic.values,Dynamic.view,List.flatMap_cons,List.flatMap_nil,List.append_nil] at cov
      exact cov
    | tier l r m =>
      have eq := values_join false l r m
      change Dynamic.values false (.tier l r m)=_ at eq
      rw [Body.rows,eq] at cov
      exact ⟨cov.parts.1,cov.parts.2.parts⟩

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
