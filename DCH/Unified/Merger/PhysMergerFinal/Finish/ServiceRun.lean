module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CommitRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Repair

def totalOverhead := overhead + 1 + serviceCost

theorem outside {R N : ℕ} (inj : Fin R ↪ Fin N) (s : Store N 10) (v : Store R 10)
    {j : Fin N} (miss : ∀ i, inj i ≠ j) :
    (RegisterMap.store inj s.reg v).reg j = s.reg j :=
  RegisterMap.outside inj s.reg v.reg miss

theorem service_runs {before after u b : Heap} {c : Suite} {s : Store R_back 10}
    (a : Service before c (s.reg ∘ access) after) (eq : s.heap = u) (part : Split u before b) :
    ∃ t, (RegisterMap.program c access).Runs s t serviceCost s.size ∧
      Split t.heap after b ∧ t.reg zero = s.reg zero ∧ t.reg rootPort = s.reg rootPort := by
  subst u
  obtain ⟨v,go,sp⟩ := a part
  have run := RegisterMap.runs _ access s.reg go
  change (RegisterMap.program c access).Runs (RegisterMap.store access s.reg (RegisterMap.gather access s))
    _ _ _ at run
  rw [RegisterMap.store_gather] at run
  exact ⟨RegisterMap.store access s.reg v,run,sp,
    outside access s v notZero,outside access s v notRoot⟩

end Repair

end DCH.Unified.Merger.PhysMergerFinal.Finish
