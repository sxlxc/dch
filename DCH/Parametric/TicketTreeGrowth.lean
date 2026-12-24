module

public import DCH.Parametric.TicketTreeIntern
public import DCH.Parametric.NavigationArena
import Mathlib.Tactic

/-! The directory never releases an address. Arena instrumentation can
therefore maintain the chain even when a ticket links to a separate chart. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1200000 in
theorem grows : ∀pc,AllocationPhase.allowed true (intern.code pc) := by decide

end DCH.Parametric.Outer.Catalog.TicketTree
