module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.FragmentCommit
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PhaseLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open Dispatch DCH.Unified.JoinDelete
open scoped Classical

namespace Phase

def forwardBranch : Action → Machine
  | .walk b => Walk.chooseHit b (Crossing.withFragment b)
  | a => branch a

def forwardStep : Machine :=
  .seq (port 27) popAndClassifyRoutine (route forwardBranch tags)

def forwardBody : Machine := .seq (port 27)
  (.seq (port 27) (prepare.toRoutine (port 27)) forwardStep) Crossing.commit

end Phase

def phaseOneRoutine : Machine :=
  repeatWhileNeq (port 0) (slot (arg 9)) (port 27) Phase.forwardBody

end DCH.Unified.Merger.DisjointCoreTwoPhase
