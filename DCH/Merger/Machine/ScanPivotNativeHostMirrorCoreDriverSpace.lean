module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverEmit
import Mathlib.Tactic

/-! Each allocated node accounts for at least 24 units of the traversal and leaves its caller frame intact. -/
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

theorem Emit.keeps (e : Emit xs h b k w n) : Physical.Extends h k := by
  induction e with
  | terminal => exact Physical.Extends.refl _
  | jump _ _ free ih => exact ih.trans (fresh_row free _)
  | fork _ _ _ free il ir => exact (il.trans ir).trans (fresh_row free _)
  | expand _ _ _ _ free il ic ir => exact ((il.trans ic).trans ir).trans (fresh_row free _)

theorem Emit.rows (e : Emit xs h b k w n) : 24*k.keys.card≤24*h.keys.card+n := by
  induction e with
  | terminal => omega
  | jump _ _ free ih | fork _ _ _ free _ ih | expand _ _ _ _ free _ _ ih =>
    rw [insertKeys,Finset.card_insert_of_notMem free]
    omega

structure Made (xs : List ℕ) (h : Storage) (b : FBody) (k : Storage) (w : Word) (n : ℕ) : Prop where
  run : Emit xs h b k w n
  stored : ∀j, Physical.Extends k j → Stored j xs b w

theorem Made.ready (a : Made xs h b k w n) : Stored k xs b w :=
  a.stored k (Physical.Extends.refl _)

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
