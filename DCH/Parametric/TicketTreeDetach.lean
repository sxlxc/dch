module

public import DCH.Parametric.TicketTreeFrame
import Mathlib.Tactic

/-! Separate the exact caller records again after interning. The logical
restriction below identifies a subheap of the output with no runtime copy. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


open IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationRetirement
variable {t : Full} {d : Directory} {b : TicketBook} {frame : ArenaRows}

def localRows (h frame : ArenaRows) := Arena.clearedRows h frame.keys.toList

theorem local_lookup {h : ArenaRows} {i : ℕ} (hi : i∉frame.keys) :
    (localRows h frame).lookup i=h.lookup i := by
  rw [localRows,Arena.clearedRows_lookup,ite_eq_right (mt Finset.mem_toList.mp hi)]

theorem Attached.detach (rep : Attached frame.keys t d b)
    (same : ∀ i∈frame.keys,t.heap.lookup i=frame.lookup i) :
    let k := localRows t.heap frame
    t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Local k t d b := by
  let k := localRows t.heap frame
  have dom : k.keys=t.heap.keys \ frame.keys := by
    rw [show k=Arena.clearedRows t.heap frame.keys.toList from rfl,Arena.clearedRows_keys,Finset.toList_toFinset]
  have dis : k.Disjoint frame := by
    intro i m
    change i∈k.keys at m
    rw [dom] at m
    exact (Finset.mem_sdiff.mp m).2
  have at_ : At (Arena.project t.heap) d b := rep.directory
  refine ⟨?_,dis,at_.move (fun i hi => local_lookup (fun fi => Finset.disjoint_left.mp rep.isolated fi hi)),
    rep.count,rep.root_⟩
  · apply Finmap.ext_lookup
    intro i
    by_cases mem : i∈frame.keys
    · rw [Finmap.lookup_union_right (fun h => dis i h mem),same _ mem]
    · by_cases live : i∈t.heap.keys
      · have inside : i∈k.keys := dom.symm ▸ Finset.mem_sdiff.mpr ⟨live,mem⟩
        rw [Finmap.lookup_union_left (Finmap.mem_keys.mp inside),local_lookup mem]
      · have away : i∉k.keys := by rw [dom];exact fun h => live (Finset.mem_sdiff.mp h).1
        rw [Finmap.lookup_union_right away,Finmap.lookup_eq_none.mpr live,Finmap.lookup_eq_none.mpr mem]

theorem split_size {h k : ArenaRows} (dis : h.Disjoint k) :
    (h ∪ k).keys.card=h.keys.card+k.keys.card := by
  rw [Finmap.keys_union]
  exact Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun i hi => dis i hi))

end DCH.Parametric.Outer.Catalog.TicketTree
