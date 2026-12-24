module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.TerminalRows
public import DCH.Unified.Merger.DisjointCoreTwoPhase.WindowPorts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Engine Fusion Dispatch
namespace Phase

theorem terminal_done {s t : State} {z : SiteData} {a : Queue}
    (tag : action z = .terminal) (h : Reach s [z] t a) :
    a = input [z] ∨ a.done = [Archive.suspend z .nil 0 ∅] ∧ a.todo = [] := by
  induction h with
  | base => exact .inl rfl
  | step _ _ _ out _ ih =>
    rcases ih with e|⟨_,e⟩
    · cases e
      rw [tag] at out
      cases out with
      | terminal _ _ _ eq =>
        subst_vars
        right
        rw [next,tag]
        exact ⟨rfl,rfl⟩
    cases e

end Phase

theorem terminal_reserve {s t : State} {z : SiteData} {a : Phase.Queue} {i r p : ℕ}
    (tag : action z = .terminal) (items : z.inner = [])
    (res : PhaseResult s t [z] a r p i) :
    a.done = [Archive.suspend z .nil 0 ∅] ∧ archiveReserve a.done = 0 := by
  rcases Phase.terminal_done tag res.visited with e|⟨e,_⟩
  · have bad := res.empty
    rw [e] at bad
    cases bad
  refine ⟨e,?_⟩
  rw [e]
  change rate_sp*0 + I_walk*z.inner.length + 0 = 0
  simp [items]

end DCH.Unified.Merger.DisjointCoreTwoPhase
