module

public import DCH.Merger.Machine.ScanPivotNativeHostMirrorCoreDriverInstall
import Mathlib.Tactic

/-! Read the initial tree root at the ordinary driver port and establish the loaded search condition on the resulting source heap. -/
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

open Direct.Junction.Ordinary Historical

/-- The node emitter returns its root at 140. -/
def mountRoot (s : Mem) (k : Storage) (root : Word) : Mem := (⟨s.reg,k⟩ : Mem).put 140 root

def resetBase : Code := assign (.clear 139)

variable {ix : Ordinary.Index} {root : Word} {s : Mem}

theorem Install.cursor (i : Install h xs k ix root n) (ex : Physical.Extends k j)
    (s : Mem) (reg : s.reg 140=root) (heap : s.heap=j) :
    resetBase.exec s=some (s.put 139 .nil) ∧ At (s.put 139 .nil) xs ix.finger := by
  have st := i.nodes.stored j ex
  rw [←heap,←reg] at st
  refine ⟨rfl,?_⟩
  rw [i.closed]
  exact ⟨rfl,trivial,st⟩

theorem Install.valid (i : Install h xs k ix root n) (win : Direct.Junction.Window h loc sl xs)
    (ex : Physical.Extends k j) :
    Direct.Junction.Window j loc sl xs ∧ Loaded xs ix 0 (numericToken (.fresh sl)) ∧
    credit ix 0 (numericToken (.fresh sl))=Dynamic.bank ix.tree := by
  have after := preserve win (i.nodes.run.keeps.trans ex)
  refine ⟨after,?_⟩
  obtain ⟨loaded,bill⟩ := Ordinary.fresh after i.seq
  rw [i.closed]
  exact ⟨loaded,bill⟩

theorem InputsAt.enter (args : InputsAt s xs red blue) (ex : Physical.Extends s.heap k) (root : Word) :
    InputsAt ((mountRoot s k root).put 139 .nil) xs red blue := by
  obtain ⟨tips,left,right,one⟩ := args
  exact ⟨⟨tips.1,tips.2.1,tips.2.2.1,tips.2.2.2⟩,
    Beam.exit_grows (grow ex) left,Beam.exit_grows (grow ex) right,one⟩

end Driver

end DCH.Merger.Physical.PaperReplace.ClippedLookup.Bands
