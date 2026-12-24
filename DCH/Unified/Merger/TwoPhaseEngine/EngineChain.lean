module
public import DCH.Unified.Merger.TwoPhaseEngine.EnginePublish
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace EngineBanks

def finish (b : Bool) : Refine.Code :=
  .seq (Refine.main (port 27)) (phaseTwoRoutine b) (Publish.program.bank M)

end EngineBanks

open EngineBanks in
def twoPhaseEngineRoutine (b : Bool) : EngineBanks.Program :=
  .seq (route (Refine.main (port 27))) ((phaseOneRoutine b).bank M)
    (RegisterMap.program (finish b) route)

namespace EngineBanks

variable {v : Opening.Mem} {y z t u : State} {regs : Fin R_win → Word}
  {s : SweepState} {b : Bool} {a : Refine.Scratch} {k i j cap peak : ℕ}

def middle (y z : State) : State := ⟨y.reg,z.heap⟩

/-- The second pass and the publisher run in the same physical registers.
The proof projects the final phase bank as well as the shared heap. -/
theorem chain (first : (phaseOneRoutine b).Runs s (Mixed.state v y z) k cap)
    (second : (phaseTwoRoutine b).Runs (Refine.packed (middle y z) (Second.scratch regs))
      (Refine.packed u a) i peak)
    (last : Publish.program.Runs u t j u.size) :
    ∃ final : Mem, let work := k+1+(i+1+j)
      (twoPhaseEngineRoutine b).Runs (start s regs) final work (max cap peak) ∧
      SweepAudit (twoPhaseEngineRoutine b) (start s regs) final work (max cap peak) ∧
      final.heap = t.heap ∧ RegisterMap.gather route final = Refine.packed t a := by
  let mid := start (Mixed.state v y z) regs
  have step : (finish b).Runs (RegisterMap.gather route mid) (Refine.packed t a) (i+1+j) peak := by
    rw [show RegisterMap.gather route mid = _ from gather]
    exact (Routine.seq_runs _ second (Publish.program.bank_runs a last)).mono le_rfl
      (max_le le_rfl second.output_size)
  have tail := RegisterMap.runs (finish b) route mid.reg step
  rw [RegisterMap.store_gather] at tail
  have go := Routine.seq_runs (route (Refine.main (port 27)))
    ((phaseOneRoutine b).bank_runs (Second.scratch regs) first) tail
  refine ⟨_,go,sweep_audit go,rfl,?_⟩
  apply (Store.mk.injEq ..).mpr
  exact ⟨funext (fun i => RegisterMap.inside ..),rfl⟩

end EngineBanks

end DCH.Unified.Merger.TwoPhaseEngine
