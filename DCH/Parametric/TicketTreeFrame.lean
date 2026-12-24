module

public import DCH.Parametric.TicketTreeArena
public import DCH.Parametric.NavigationRetirement
import Mathlib.Tactic

/-! Represent the directory on its own heap or as a region of a larger
chart. Framing moves only the proof and costs no machine instructions. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


open IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationRetirement
abbrev ArenaRows := HeapFrame.Rows 6
variable {h k : ArenaRows} {d : Directory} {b : TicketBook}

theorem At.areaKeys (rep : At (Arena.project h) d b) : d.area⊆h.keys := by
  rw [←Arena.project_keys (F:=4) h]
  exact Finset.union_subset rep.resident rep.index.stored.live

theorem At.move (rep : At (Arena.project h) d b)
    (keep : ∀i∈d.area,k.lookup i=h.lookup i) :
    At (Arena.project k) d b := by
  have same (i) (hi : i∈d.area) : (Arena.project k).lookup i=(Arena.project h).lookup i := by
    rw [Arena.project_lookup,Arena.project_lookup,keep i hi]
  have rows : Records (Arena.project k) d :=
    fun i hi => (same i (Finset.mem_union_left _ hi)).trans (rep.rows _ hi)
  exact ⟨⟨rep.index.stored.mono (fun i hi => same i (Finset.mem_union_right _ hi)),
    rep.index.separate,table_of_records rows,rep.index.references,rep.index.disjoint⟩,
    rep.model,rows,rep.count⟩

structure Local (h : ArenaRows) (s : Full) (d : Directory) (b : TicketBook) : Prop where
  model : At (Arena.project h) d b
  count : Numbers s b.next
  root_ : s.reg 0=root d.tree

variable {s : Full} {frame : ArenaRows}

theorem Local.attach (rep : Local h s d b) (heap : s.heap=h ∪ frame)
    (dis : h.Disjoint frame) : Attached frame.keys s d b := by
  have keep (i) (hi : i∈h.keys) : s.heap.lookup i=h.lookup i := by
    rw [heap,Finmap.lookup_union_left (Finmap.mem_keys.mp hi)]
  refine ⟨rep.model.move (k:=s.heap) (fun i hi => keep _ (rep.model.areaKeys hi)),
    rep.count,rep.root_,?_,?_⟩
  · rw [heap,Finmap.keys_union];exact Finset.subset_union_right
  · exact Finset.disjoint_left.mpr (fun i fi di => dis i (rep.model.areaKeys di) fi)

end DCH.Parametric.Outer.Catalog.TicketTree
