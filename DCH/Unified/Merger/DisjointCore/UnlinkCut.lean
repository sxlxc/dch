module
public import DCH.Unified.Merger.DisjointCore.ReleaseCut
public import DCH.Unified.JoinDelete.SubOps
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine DCH.Unified.JoinDelete
open TieBookWrapper (Heap Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : Mem} {root : ℕ}

theorem Cut.both {x : Data} {d : Bool} {c : Cut} (m : c ∈ x.cuts d) :
    c ∈ x.cuts false ++ x.cuts true := by
  cases d
  · exact List.mem_append_left _ m
  exact List.mem_append_right _ m

theorem Graph.cut_unique {x : Data} {h : Heap} (graph : Graph x root h)
    {d : Bool} {c : Cut} (m : c ∈ x.cuts d) : c.ids.Nodup := by
  have nd := graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  exact (List.nodup_flatMap.mp nd.2.1.2.1).1 _ (Cut.both m)

theorem LiveGraph.cut_keep {x : Data} {h g : Heap} {tab : IncidentTable}
    (live : LiveGraph x root h g tab) {i : ℕ} {row : TieBookWrapper.Row}
    (m : i ∈ (x.cuts false ++ x.cuts true).flatMap Cut.ids) (rd : h.lookup i = some row) :
    g.lookup i = some row := by
  refine (live.placed.keep _ (Finmap.mem_of_lookup_eq_some rd) ?_).trans rd
  intro v n
  have off := (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_cons.mp live.graph.unique).2).1).2.2
  have ne := fun j z => (off j z _ m).symm
  have k := List.mem_toFinset.mp n
  exact ⟨ne _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem k))),
    ne _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem k)))⟩

/-- The local preconditions hold at every index of either lane, with arbitrary
additional heap rows. The index is used only by the proof. -/
theorem Graph.unlinkCut {x : Data} {h : Heap} (graph : Graph x root h)
    (sub : SymbolicCreate.HeapSub h s.heap) (d : Bool) (i : ℕ) (hi : i < (x.cuts d).length)
    (cur : s.reg 0 = .ptr (x.cuts d)[i].addr) (top : s.reg 9 = .ptr root) :
    let ids := (x.cuts d).map Cut.addr
    ∃ t, (unlinkAndReleaseCutRoutine d).Runs s t 21 s.size ∧
      t.heap = unlinkedCut s.heap root d (x.cuts d)[i] (ids.take i).getLast? ids[i+1]? ∧
      t.heap.keys = (x.cuts d)[i].eraseKeys s.heap.keys ∧
      (x.cuts d)[i].addr ∉ t.heap ∧ t.reg 9 = s.reg 9 := by
  have live (j) (m : j ∈ (x.cuts d).map Cut.addr) : j ∈ s.heap := by
    obtain ⟨k,n,rfl⟩ := List.mem_map.mp m
    obtain ⟨l,hl,rfl⟩ := List.mem_iff_getElem.mp n
    exact Finmap.mem_of_lookup_eq_some (sub _ _ ((graph.lanes d).cut _ hl).2.2)
  exact unlinkAndReleaseCutRoutine_runs d cur top (sub _ _ ((graph.lanes d).cut i hi).2.2)
    (Finmap.mem_of_lookup_eq_some (sub _ _ graph.header))
    (fun _ m => live _ (List.mem_of_mem_take (List.mem_of_getLast? m)))
    (fun _ m => live _ (List.mem_of_getElem? m)) (graph.cut_unique (List.getElem_mem hi))
    (Finmap.mem_of_lookup_eq_some (sub _ _ ((graph.lanes d).cut _ hi).1))
    (Finmap.mem_of_lookup_eq_some (sub _ _ ((graph.lanes d).cut _ hi).2.1))

/-- The indexed heap changes locator and cache rows only. In particular, the
same unlink works in the published representation with a disjoint frame. -/
theorem LiveGraph.unlinkCut {x : Data} {h g f : Heap} {tab : IncidentTable}
    (live : LiveGraph x root h g tab) (sp : TieBookWrapper.Split s.heap g f)
    (d : Bool) (i : ℕ) (hi : i < (x.cuts d).length)
    (cur : s.reg 0 = .ptr (x.cuts d)[i].addr) (top : s.reg 9 = .ptr root) :
    let ids := (x.cuts d).map Cut.addr
    ∃ t, (unlinkAndReleaseCutRoutine d).Runs s t 21 s.size ∧
      t.heap = unlinkedCut s.heap root d (x.cuts d)[i] (ids.take i).getLast? ids[i+1]? ∧
      t.heap.keys = (x.cuts d)[i].eraseKeys s.heap.keys ∧
      (x.cuts d)[i].addr ∉ t.heap ∧ t.reg 9 = s.reg 9 := by
  have old {j} (m : j ∈ h) : j ∈ s.heap := by
    rw [sp.eq];exact Finmap.mem_union.mpr (.inl (live.placed.old m))
  have key (j) (m : j ∈ (x.cuts d).map Cut.addr) : j ∈ s.heap := by
    obtain ⟨k,n,rfl⟩ := List.mem_map.mp m
    obtain ⟨l,hl,rfl⟩ := List.mem_iff_getElem.mp n
    exact old (Finmap.mem_of_lookup_eq_some ((live.graph.lanes d).cut _ hl).2.2)
  have rd := ((live.graph.lanes d).cut i hi).2.2
  have m := List.getElem_mem hi
  exact unlinkAndReleaseCutRoutine_runs d cur top (sp.read (live.cut_keep
    (List.mem_flatMap.mpr ⟨_,Cut.both m,List.mem_cons_self⟩) rd))
    (old (Finmap.mem_of_lookup_eq_some live.graph.header))
    (fun _ n => key _ (List.mem_of_mem_take (List.mem_of_getLast? n)))
    (fun _ n => key _ (List.mem_of_getElem? n)) (live.graph.cut_unique m)
    (old (Finmap.mem_of_lookup_eq_some ((live.graph.lanes d).cut _ hi).1))
    (old (Finmap.mem_of_lookup_eq_some ((live.graph.lanes d).cut _ hi).2.1))

end DCH.Unified.Merger.DisjointCore
