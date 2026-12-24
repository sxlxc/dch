module

public import DCH.Unified.Merger.PhysMergerImpl.Reclaim
public import DCH.Unified.Merger.PhysMergerImpl.Create
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

open MergerReplaceCycle (total scratch enough)

/-- Same register file as creation. Only the low bank is needed for destruction. -/
def reclaimRoutine : Routine total 10 := reclaimFullRoutine.bank scratch

theorem reclaimRoutine_runs (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable)
    (phi : ℕ) (s : Store total 10) (owned frame : Rows 10)
    (rep : PhysRep d dir I loc phi owned) (heap : s.heap = owned ∪ frame)
    (sep : owned.Disjoint frame) (root : s.reg ⟨9,by have := enough;omega⟩ = .ptr dir) :
    ∃ t work, reclaimRoutine.Runs s t work s.size ∧ t.heap = frame ∧
      work ≤ C * (1 + owned.keys.card) := by
  obtain ⟨u,k,go,hu,fee⟩ := reclaim_runs_low d dir I loc phi (s.base (R:=regs) (K:=scratch))
    owned frame rep heap sep root
  have lift := reclaimFullRoutine.bank_runs (s.extra (R:=regs) (K:=scratch)) go
  rw [Store.extend_base] at lift
  exact ⟨_,k,lift,hu,fee⟩

end DCH.Unified.Merger.PhysMergerImpl
