module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.EventOutput
public import DCH.Unified.Merger.DisjointCoreTwoPhase.EventPorts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

namespace Cleanup

def clock (m : ℕ) := retired.rate*(1+m)

theorem routine_keep {s : State} {h frame : Heap} (part : Split s.heap h frame)
    (garbage : retired.owns (s.reg (port 0)) h) :
    ∃ t, routine.Runs s t (clock h.keys.card) s.size ∧
      t.heap = frame ∧ t.size + h.keys.card = s.size ∧
      saved t (cell 34) = saved s (cell 34) ∧ saved t (cell 33) = saved s (cell 33) := by
  obtain ⟨t,go,hp,sz,bank⟩ := routine_runs part garbage
  exact ⟨t,go,hp,sz,by rw [bank];exact ⟨rfl,rfl⟩⟩

end Cleanup

end DCH.Unified.Merger.DisjointCoreTwoPhase
