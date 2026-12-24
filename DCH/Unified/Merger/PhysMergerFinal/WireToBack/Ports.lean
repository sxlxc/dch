module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire
public import DCH.Unified.Merger.PhysMergerFinal.BackChain
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.WireToBack
open PointerMachine DisjointCore DisjointCoreBack MergerBands SpineBack
open BackChain (BackChainWidth)

abbrev WireToBackWidth := BackChainWidth + 24

theorem coreWidth : R_core ≤ WireToBackWidth :=
  BackChain.coreWidth.trans (Nat.le_add_right ..)

theorem room : 10 ≤ WireToBackWidth := hregs.trans coreWidth

def wirePort (i : Fin 24) : Fin WireToBackWidth := Banks.right BackChainWidth 24 i
def backPort (i : Fin BackChainWidth) : Fin WireToBackWidth := Fin.castAdd 24 i

/-- The owner bank follows the queue bank within bridge repair. -/
def ownerHead : Fin BridgeWidth := Banks.right QueueWidth 18 16
def walkHead : Fin 32 := Fin.castAdd 16 (1 : Fin 16)

def ownerHeadPort : Fin BackChainWidth :=
  BackChain.spinePorts (Fin.castAdd R_refresh (Banks.right R_core Total
    (Fin.castAdd 32 (Fin.castAdd 64 (Fin.castAdd CutWidth ownerHead)))))

def walkHeadPort : Fin BackChainWidth :=
  BackChain.spinePorts (Fin.castAdd R_refresh (Banks.right R_core Total
    (Banks.right StageWidth 32 walkHead)))

def boxSourcePort : Fin BackChainWidth := BackChain.sourcePorts (BackPrep.hullSource 4)

def siteSourcePort (east : Bool) (i : Fin 8) : Fin BackChainWidth :=
  BackChain.sourcePorts (BackPrep.siteSource (if east then BackPrep.eastPort i else BackPrep.westPort i))

/-- BackPrep reads the common job source during loading and the two archive
endpoints during linking. The owner and walk destination slots are also fed. -/
def wireRoutes : List (Fin BackChainWidth × Fin 24) :=
  [(boxSourcePort, 1), (ownerHeadPort, 1), (walkHeadPort, 1),
    (siteSourcePort false 2, CrossingWire.siteHeadReg false),
    (siteSourcePort false 3, CrossingWire.siteTailReg false),
    (siteSourcePort true 2, CrossingWire.siteHeadReg true),
    (siteSourcePort true 3, CrossingWire.siteTailReg true)]

end DCH.Unified.Merger.PhysMergerFinal.WireToBack
