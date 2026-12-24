module
public import DCH.Unified.Merger.DisjointCoreWindow.QueuedDeck
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open SymbolicApply

/-- The queue exposes exactly the center and root ports used for retirement. -/
abbrev releaseQueuedCut := releaseCenter

variable {s : Store R_win 10} {r : ℕ} {c : Cut} {p q : Option ℕ} {row : Row}

theorem releaseQueuedCut_runs (cur : s.reg (win 46) = .ptr c.addr)
    (root : s.reg (win 31) = .ptr r) (header : s.heap.lookup r = some row)
    (rd : s.heap.lookup c.addr = some (cutRow c (optPtr p) (optPtr q)))
    (left : ∀ i ∈ p, i ∈ s.heap) (right : ∀ i ∈ q, i ∈ s.heap)
    (nd : c.ids.Nodup) (l : c.left.cache ∈ s.heap) (rr : c.right.cache ∈ s.heap) :
    ∃ t, releaseQueuedCut.Runs s t 28 s.size ∧
      t.heap = unlinkedCut s.heap r (decide (.ptr c.addr ≠ row 6)) c p q ∧
      t.heap.keys = c.eraseKeys s.heap.keys ∧ c.addr ∉ t.heap ∧ t.size + 3 = s.size ∧
      ∀ j, t.reg (win j) = s.reg (win j) :=
  releaseCenter_runs cur root header rd left right nd l rr

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
