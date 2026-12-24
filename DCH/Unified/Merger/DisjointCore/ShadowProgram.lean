module
public import DCH.Unified.Merger.DisjointCore.ShadowSign
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Shadow
open PointerMachine DCH.Merger.Physical.BridgeCode PerturbCmp
open scoped Classical

/-- Slots 0 and 1 are the candidate and its neighbor. Slots 2 through
5 are the two defining caches of the ray and its hit descriptor. -/
def sidePorts (high : Bool) : Fin 6 → Slot :=
  if high then ![1,0,2,3,4,5] else ![0,1,2,3,4,5]
def sideTest (high wall : Bool) : Code :=
  if wall then check polyRayShadow ![0,1,2,3,4] true
  else check polySideOfMeet (sidePorts high) false

def columnTest (high wall : Bool) : Code :=
  if wall then check polyCmpX ![4,0] high
  else check polyMeetXVsPt ![2,3,4,5,0] high

def test (high wall : Bool) : Code :=
  .seq (columnTest high wall) (.seq (.atom (.assignment (.clear 11)))
    (.branch (.equal 14 11) (.branch (.equal 1 11) (.skip) (sideTest high wall)) .skip))

def chooseHit (high : Bool) : Code :=
  .branch (.equal 4 11) (output false)
    (.branch (.equal 5 11) (test high true) (test high false))

def descriptor : Code :=
  ops [.read 13 0 2,.read 13 1 3,.read 13 2 4,.read 13 3 5]

def neighbor (high : Bool) : Code :=
  .seq (ops [.read 12 9 0,.read 0 6 15,.read 15 (if high then 3 else 1) 1])
    (.branch (.equal 1 11) .skip (load 1 2 1))

def program (high : Bool) : Code :=
  .seq (.atom (.assignment (.clear 11))) (.branch (.equal 13 11) (output false)
    (.seq (neighbor high) (.seq descriptor (chooseHit high))))

def cost := (program false).cost + (program true).cost + 13

end DCH.Unified.Merger.DisjointCore.Shadow
