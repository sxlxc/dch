module

import Lean
import DCH

#print axioms DCH.fullyDynamicHull
#print axioms DCH.semidynamicLowerBound
#print axioms DCH.Merger.existsWithBounds

open Lean in
run_cmd do
  let header := (← getEnv).header
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  for mod in header.moduleNames, data in header.moduleData do
    if (`DCH).isPrefixOf mod then
      modules := modules + 1
      for decl in data.constNames do
        declarations := declarations + 1
        for ax in ← collectAxioms decl do
          unless allowed.contains ax do
            throwError "{decl} in {mod} depends on unexpected axiom {ax}"
  logInfo m!"Checked {declarations} declarations across {modules} DCH modules."
