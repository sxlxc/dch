module
public import DCH.Unified.Merger.TwoPhaseEngine.SweepDividers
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

variable {S T : Finset Point} {H : Finset Shortcut}
variable {τ : Params} {d : Bool}
  {s t : State} {x : Data} {h base frame : Heap} {items : List (Item S T H)}
  {prior fresh : List Event} {batch : List ℕ} {done : List SiteData}
  {W : EdgeWindows S (discretize T H)} {item : Item S T H}
  {a b k : ℕ}

/-- Expose the exact heap to be carried past cleanup. The separator
rows and their cache reads survive removal of both patch and tickets. -/
theorem release_partition {o f out final : Heap} {ids : List ℕ}
    (physical : ∀ e ∈ fresh, DividerAt h t.heap e)
    (part : Split t.heap o out) (slots : Split out (Emit.eventHeap fresh) final)
    (rows : Region final (h ∪ f) (ids ++ done.flatMap SiteData.ids ++ dividers fresh)) :
    ∃ divHeap : Heap, Split (divHeap ∪ (h ∪ f)) divHeap (h ∪ f) ∧
      divHeap.keys = (dividers fresh).toFinset ∧
      Region final (divHeap ∪ (h ∪ f)) (ids ++ done.flatMap SiteData.ids) ∧
      (dividers fresh).Nodup ∧ (fresh.map Event.slot).Disjoint (dividers fresh) ∧
      ∀ e ∈ fresh, e.row 2 = .ptr e.query.sep ∧
        SymbolicBridgeSearch.SymSepRow (divHeap ∪ (h ∪ f)) e.query.sep e.query.z := by
  obtain ⟨phy,above,reg,nd,off,read⟩ := release_dividers physical part slots rows
  obtain ⟨divHeap,split,keys⟩ := reg.split
  rw [split.eq] at above read
  exact ⟨divHeap,⟨rfl,split.sep⟩,keys,above,nd,off,read⟩

theorem History.released_partition {o f out final : Heap} {ids : List ℕ}
    (hist : History h τ W (o ∪ (h ∪ f)) s [] items t.heap t done fresh a b k)
    (part : Split t.heap o out) (slots : Split out (Emit.eventHeap fresh) final)
    (rows : Region final (h ∪ f) (ids ++ done.flatMap SiteData.ids ++ dividers fresh)) :
    ∃ divHeap : Heap, Split (divHeap ∪ (h ∪ f)) divHeap (h ∪ f) ∧
      divHeap.keys = (dividers fresh).toFinset ∧
      Region final (divHeap ∪ (h ∪ f)) (ids ++ done.flatMap SiteData.ids) ∧
      (dividers fresh).Nodup ∧ (fresh.map Event.slot).Disjoint (dividers fresh) ∧
      ∀ e ∈ fresh, e.row 2 = .ptr e.query.sep ∧
        SymbolicBridgeSearch.SymSepRow (divHeap ∪ (h ∪ f)) e.query.sep e.query.z :=
  release_partition hist.divider_rows part slots rows

end DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
