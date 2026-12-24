module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Cleanup
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PackRead
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open DCH.Unified.JoinDelete
open FingerTree24Mut (Step)

/-- The archive is a stack, so the right equality is encountered first.
The register is local to a single run of fragments. -/
def pendingEq := arg 7

def releaseEnd : Machine := embed Cleanup.endpoint.lift.code

def discardCuts : Machine := .seq (port 27)
  (rRead (port 0) 1 (slot (arg 3))) Cleanup.routine

def pushBandJob : Step R_tp 10 := .seqList [
  .copy (slot (arg 3)) (port 0),.read (port 0) 1 (slot (arg 3)),
  .write (port 0) 6 (port 0),.write (port 0) 9 (slot (cell 25)),
  .copy (port 0) (slot (cell 25))]

def flushEnd : Machine := .seq (port 27) (rCopy (slot pendingEq) (port 0))
  (.seq (port 27) releaseEnd (rClear (slot pendingEq)))

def saveEnd : Step R_tp 10 := .seqList [
  .clear (slot pendingEq),.copy (slot (arg 3)) (port 1),.read (port 1) 3 (slot pendingEq),
  .read (port 1) 2 (port 0),.read (port 1) 1 (slot (arg 3)),.free (port 1)]

/-- Reuse the left header. The right locator is read from the suspended
descriptor, so no cursor register has to survive a cut-to-cut deletion. -/
def matchEnd : Step R_tp 10 := .seqList [
  .read (slot pendingEq) 4 (port 1),.write (slot (arg 3)) 3 (slot pendingEq),
  .write (slot (arg 3)) 4 (port 1),.write (slot (arg 3)) 8 (slot (arg 9)),
  .clear (slot pendingEq)]

def finishPair : Machine := .seq (port 27) (rRead (slot (arg 3)) 3 (port 0))
  (.seq (port 27) releaseEnd (.seq (port 27) (matchEnd.toRoutine (port 27))
    (pushBandJob.toRoutine (port 27))))

/-- Field 8 is nil for complete jobs, the low bound for an equality
followed by a cut, and the header for a cut followed by an equality. -/
def inspectEnd : Machine := .seq (port 27) (rRead (slot (arg 3)) 8 (port 1))
  (ifEq (port 1) (port 0) finishPair flushEnd)

def pendingBody : Machine := ifEq (slot (arg 3)) (slot (arg 9)) flushEnd
  (.seq (port 27) (rRead (slot (arg 3)) 7 (port 0))
    (ifEq (port 0) (slot (arg 3)) discardCuts
      (ifEq (port 0) (slot (arg 9)) flushEnd inspectEnd)))

def pendingLoop : Machine :=
  repeatWhileNeq (slot pendingEq) (slot (arg 9)) (port 27) pendingBody

def beginPair : Machine := .seq (port 27) (saveEnd.toRoutine (port 27))
  (.seq (port 27) releaseEnd pendingLoop)

def dropLeft : Machine := .seq (port 27) (rCopy (slot (arg 3)) (port 0)) discardCuts

def halfJob : Machine := ifEq (port 1) (port 0) dropLeft beginPair

def classifyJob : Machine := .seq (port 27) (rRead (slot (arg 3)) 8 (port 1))
  (ifEq (port 1) (slot (arg 9)) (pushBandJob.toRoutine (port 27)) halfJob)

end DCH.Unified.Merger.DisjointCoreTwoPhase.Fusion
