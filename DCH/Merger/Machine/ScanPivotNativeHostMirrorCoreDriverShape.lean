module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverOwned
import Mathlib.Tactic

/-! The interpretation of a tier is independent of all heap changes preserving the same source segment. -/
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

theorem old_move (before : Segment h xs) (after : Segment k xs) (mem : member xs a) :
    Shadow.move k xs true a=Shadow.move h xs true a := by
  cases a with
  | start | high => rfl
  | cell i =>
    obtain ⟨v,hv,rfl⟩ := List.mem_iff_getElem.mp (show i∈xs from mem)
    rw [←row_real hv]
    exact (maps after v hv.le).2.trans (maps before v hv.le).2.symm

theorem same_shape (before : Segment h xs) (after : Segment k xs) (cov : Covers xs b.rows) :
    shape k xs b=shape h xs b := by
  cases b with
  | end_ => rfl
  | down x => cases x with | mk lo hi tree => cases tree <;> rfl
  | strip ls => cases ls <;> rfl
  | rise t =>
    cases t with
    | empty | single => rfl
    | tier l r m =>
      have eq := values_join false l r m
      change Dynamic.values false (.tier l r m)=_ at eq
      rw [Body.rows,eq] at cov
      have rp : r.rows≠[] := by have := r.small;intro e;rw [e,List.length_nil] at this;omega
      have right := cov.parts.2.parts.2 _ (List.mem_of_head? (last_digit r.rows rp).2)
      rw [shape,shape,old_move before after right]

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
