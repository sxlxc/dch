module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverPrivate
public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverSeed
import Mathlib.Tactic

/-! The stored suspended finger points only into the rows from the same splitter installation. -/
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

theorem Emit.owned (e : Emit xs h b k w n) : Private k h.keys w := by
  induction e with
  | terminal => exact .stop
  | jump _ child free ih => exact Private.write free child.keeps.keys ih .stop .stop
  | fork _ left right free a b =>
    exact Private.write free (left.keeps.trans right.keeps).keys (a.extend right.keeps)
      (b.move left.keeps.keys (Physical.Extends.refl _)) .stop
  | expand _ left mid right free a b c =>
    have keep := left.keeps.trans mid.keeps
    exact Private.write free (keep.trans right.keeps).keys (a.extend (mid.keeps.trans right.keeps))
      (b.move left.keeps.keys right.keeps) (c.move keep.keys (Physical.Extends.refl _))

variable {ix : Ordinary.Index} {root : Word} {s t : Mem}

theorem Install.parked (i : Install h xs k ix root n) (ex : Physical.Extends k s.heap)
    (port : s.reg 140=root) (walk : follows s t) :
    Private t.heap h.keys (t.reg 140) :=
  walk.private_at (port.symm ▸ i.nodes.run.owned.extend ex)

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
