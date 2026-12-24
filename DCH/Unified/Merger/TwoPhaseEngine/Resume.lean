module
public import DCH.Unified.Merger.TwoPhaseEngine.SweepPhysical
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands CertRefine ColumnRay PerturbCmp Overlay Fusion Refine Refine.Stationary
open TieBookWrapper (Heap Split)
open GuardWindowBridge Schedule DisjointCoreBack
open scoped Classical

open FingerTree24Mut (Step)

def visitWith (p : Routine₁) : Routine₁ := .seq cur (bank (init.toRoutine (port 27))) p

/-- Continue from a queue whose patch and selected contacts have already been prepared. -/
def resume (p : Routine₁) : WideProgram := .seq (route cur)
  (RegisterMap.program (visitWith p) route) (liftSweep (releasePatchAfter (.skip _ _)))

section
variable {v : Opening.Mem} {y z t : State} {p : Routine₁}
  {a b c e : Contact.Bank} {w u : Word} {o rest : Heap} {vs : List Loc} {k i cap q : ℕ}

theorem resume_runs
    (run : p.Runs (load (enter y z) a b w) (load t c e u) i cap)
    (part : Split t.heap o rest) (pad : Padded z vs q o) :
    ∃ last, let work := 14 + i + C_col_free*(1+vs.length)
      (resume p).Runs (mid v y z a b w) (mid v t last c e u) work cap ∧
      SweepAudit (resume p) (mid v y z a b w) (mid v t last c e u) work cap ∧
      last.heap = rest := by
  have load_ : (init.toRoutine (port 27)).Runs ⟨y.reg,z.heap⟩ (enter y z) 11 z.size :=
    (Step.sound _ _ rfl).1
  have call : (visitWith p).Runs (load ⟨y.reg,z.heap⟩ a b w) (load t c e u) (12+i) cap :=
    (Routine.seq_runs _ (bank_runs a b w load_) run).mono le_rfl (max_le run.input_size le_rfl)
  have first := route_runs (v:=v) (z:=z) call
  obtain ⟨last,free,_,hp⟩ := releasePatchAfter_runs (v:=Banks.store v.reg t.reg rest)
    (z:=⟨z.reg,t.heap⟩) (Routine.skip_runs _) part pad
  have tail : (liftSweep (releasePatchAfter (.skip _ _))).Runs (mid v t ⟨z.reg,t.heap⟩ c e u)
      (mid v t last c e u) (0+1+C_col_free*(1+vs.length)) t.size := by
    unfold mid Mixed.state
    rw [hp]
    exact liftSweep_runs free
  have go : (resume p).Runs (mid v y z a b w) (mid v t last c e u)
      (14+i+C_col_free*(1+vs.length)) cap :=
    (Routine.seq_runs _ first tail).mono (by omega) (max_le le_rfl run.output_size)
  exact ⟨last,go,sweep_audit go,hp⟩

end

end DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
