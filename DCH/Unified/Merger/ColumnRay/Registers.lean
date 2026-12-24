module
public import DCH.Unified.Merger.ColumnRay.Probe
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FusionLoad
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

def laneReg (i : Fin 32) : Fin R_core := Fin.castLE (by unfold R_core;omega) i
def bankRegs (s : StoreCol) (i : Fin 32) := saved s (laneReg i)
def high (i : Fin 32) := slot (laneReg i)

end DCH.Unified.Merger.ColumnRay
