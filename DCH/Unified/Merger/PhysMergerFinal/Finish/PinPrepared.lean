module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinBridge
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Service
import Mathlib.Tactic

/-! Read the pre-service graph columns preserved across preparation. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open TieBookWrapper (Heap Row Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000


namespace Repair
variable {x : Data} {placed h : Heap} {tab : IncidentTable} {w : SpineBack.Window}
  {I : Inputs} {G : Finset Point} {root : ℕ}

theorem Prepared.restored (a : Prepared x tab w I G root placed h) : Restored x placed h :=
  a.prior

end Repair
end DCH.Unified.Merger.PhysMergerFinal.Finish
