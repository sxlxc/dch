module
public import DCH.Unified.Merger.TwoPhaseEngine.SweepRoute
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands CertRefine ColumnRay PerturbCmp Overlay Fusion Refine Refine.Stationary
open TieBookWrapper (Heap Split)
open FingerTree24Mut (Step)
open scoped Classical

def init : Step R_tp 10 := .seqList [
  .copy (port 1) (port 0),.clear (slot (arg 2)),.clear (slot (arg 3)),
  .clear (slot (cell 29)),.clear (slot (cell 31)),.clear (slot (cell 33))]

def enter (y z : State) : State :=
  let s : State := ⟨y.reg,z.heap⟩
  let t := ((s.put (port 0) (y.reg (port 1))).put (slot (arg 2)) .nil).put (slot (arg 3)) .nil
  ((t.put (slot (cell 29)) .nil).put (slot (cell 31)) .nil).put (slot (cell 33)) .nil

theorem enter_regs (y z : State) :
    let t := enter y z
    t.reg (port 0) = y.reg (port 1) ∧ saved t (arg 3) = .nil ∧
      saved t (cell 29) = .nil ∧ saved t (cell 31) = .nil ∧ saved t (cell 33) = .nil ∧
      saved t (arg 9) = saved y (arg 9) ∧ saved t (Emit.source 3) = saved y (Emit.source 3) := by
  simp (disch := first | exact apart _ _ | exact (apart _ _).symm | apply slots_ne;decide)
    [enter,reg_saved,Store.put]

def visit (d : Bool) : Routine₁ := .seq cur (bank (init.toRoutine (port 27))) (sweep d)
def opened (d : Bool) : WideProgram := .seq (route cur)
  (liftSweep (orderedPatch d)) (RegisterMap.program (visit d) route)
def program (d : Bool) : WideProgram := .seq (route cur)
  (opened d) (liftSweep (releasePatchAfter (.skip _ _)))

variable {v : Opening.Mem} {y z t : State} {d : Bool} {s : SweepState}
  {a b c e : Contact.Bank} {w u : Word} {o rest : Heap} {vs : List Loc} {k i cap q : ℕ}

theorem program_runs
    (open_ : (orderedPatch d).Runs s (Mixed.state v y z) k cap)
    (run : (sweep d).Runs (load (enter y z) a b w) (load t c e u) i cap)
    (part : Split t.heap o rest) (pad : Padded z vs q o) :
    ∃ last, let work := k + 15 + i + C_col_free*(1+vs.length)
      (program d).Runs (widen s a b w) (mid v t last c e u) work cap ∧
      SweepAudit (program d) (widen s a b w) (mid v t last c e u) work cap ∧
      last.heap = rest := by
  have load_ : (init.toRoutine (port 27)).Runs ⟨y.reg,z.heap⟩ (enter y z) 11 z.size :=
    (Step.sound _ _ rfl).1
  have call : (visit d).Runs (load ⟨y.reg,z.heap⟩ a b w) (load t c e u) (12+i) cap :=
    (Routine.seq_runs _ (bank_runs a b w load_) run).mono le_rfl (max_le open_.output_size le_rfl)
  have first : (opened d).Runs (widen s a b w) (mid v t ⟨z.reg,t.heap⟩ c e u) (k+13+i) cap :=
    (Routine.seq_runs _ (liftSweep_runs open_) (route_runs call)).mono (by omega) (max_le le_rfl le_rfl)
  obtain ⟨last,free,_,hp⟩ := releasePatchAfter_runs (v:=Banks.store v.reg t.reg rest)
    (z:=⟨z.reg,t.heap⟩) (Routine.skip_runs _) part pad
  have tail : (liftSweep (releasePatchAfter (.skip _ _))).Runs (mid v t ⟨z.reg,t.heap⟩ c e u)
      (mid v t last c e u) (0+1+C_col_free*(1+vs.length)) t.size := by
    unfold mid Mixed.state
    rw [hp]
    exact liftSweep_runs free
  have go : (program d).Runs (widen s a b w) (mid v t last c e u)
      (k+15+i+C_col_free*(1+vs.length)) cap :=
    (Routine.seq_runs _ first tail).mono (by omega) (max_le le_rfl run.output_size)
  exact ⟨last,go,sweep_audit go,hp⟩

end DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
