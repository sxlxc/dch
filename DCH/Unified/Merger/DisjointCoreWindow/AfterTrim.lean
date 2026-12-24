module
public import DCH.Unified.Merger.DisjointCoreWindow.ClearWindow
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

namespace ArchivePath

variable {x : Data} {r : ℕ} {h g k w : Heap} {base tab : IncidentTable}
  {dead : Finset ℕ} {s : Store R_win 10} {a : Anchors} {b : Bool}

def laneIds (x : Data) := x.all.map Loc.addr ++ x.all.map Loc.cache ++ x.all.map Loc.node

theorem lane_away (graph : Graph x r h) (i : ℕ) (m : i ∈ laneIds x) :
    i ≠ r ∧ i ∉ both (archives x) := by
  obtain ⟨root,rest⟩ := List.nodup_cons.mp graph.unique
  have sep := (List.nodup_append.mp rest).2.2
  refine ⟨fun e => root (e ▸ List.mem_append_left _ (List.mem_append_left _ m)),?_⟩
  rw [both_eq]
  intro hit
  obtain ⟨z,n,eq⟩ := List.mem_map.mp hit
  exact sep _ (List.mem_append_left _ m) _ (List.mem_flatMap.mpr ⟨z,n,
    show z.addr ∈ z.ids by simp [SiteData.ids]⟩) eq.symm

theorem Detached.pivot (det : Detached x r k w s)
    (live : LiveGraph x r h g base) (log : ReleaseLog x g base ∅ k tab dead)
    (pos : Located x b a) : PivotRows a (tab a.pivot) w := by
  obtain ⟨i,hi,e,_⟩ := pos.source
  have mp := inAll (e ▸ List.getElem_mem hi : a.pivot ∈ x.lane b)
  have keep (j) (m : j ∈ laneIds x) := det.same j (lane_away live.graph j m).1
    (lane_away live.graph j m).2
  have rd := log.pivot live pos
  obtain ⟨q,lk,more⟩ := rd.node
  have out {j} (mem : j ∈ h) : (tab a.pivot).addr ≠ j :=
    fun eq => log.fresh live _ mp (eq.symm ▸ mem)
  have away : (tab a.pivot).addr ∉ both (archives x) := by
    rw [both_eq]
    intro hit
    obtain ⟨z,m,eq⟩ := List.mem_map.mp hit
    apply out (j:=z.addr) _ eq.symm
    rw [← Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
    exact .tail _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨z,m,by simp [SiteData.ids]⟩))
  exact ⟨(keep _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem mp)))).trans rd.loc,
    (keep _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mp)))).trans rd.cache,
    ⟨_,(keep _ (List.mem_append_right _ (List.mem_map_of_mem mp))).trans lk,more⟩,
    (det.same _ (out (Finmap.mem_of_lookup_eq_some live.graph.header)) away).trans rd.record,
    rd.distinct,rd.apart⟩

theorem stripped_keys (a : Anchors) (i : IncidentRec) (eq : w.keys = k.keys) :
    (stripped a i w).keys = (stripped a i k).keys := by
  simp only [stripped,Anchors.rest,Finmap.keys_erase,eq]

end ArchivePath

end DCH.Unified.Merger.DisjointCoreWindow
