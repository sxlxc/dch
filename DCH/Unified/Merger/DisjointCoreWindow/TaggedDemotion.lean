module
public import DCH.Unified.Merger.DisjointCoreWindow.TaggedBase
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

namespace TaggedLane
open ArchivePath Scrubbing

variable {x : Data} {r : ℕ} {old h k w : Heap} {p v : Loc}
  {vs : List Loc} {base tab : IncidentTable} {dead : Finset ℕ}

theorem node_apart (gr : Graph x r old) (mv : v ∈ x.all) (mp : p ∈ x.all) :
    v.addr ≠ p.node ∧ v.cache ≠ p.node := by
  have sep := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_cons.mp gr.unique).2).1).1).2.2
  exact ⟨sep _ (List.mem_append_left _ (List.mem_map_of_mem mv)) _ (List.mem_map_of_mem mp),
    sep _ (List.mem_append_right _ (List.mem_map_of_mem mv)) _ (List.mem_map_of_mem mp)⟩

theorem node_key (mv : v ∈ x.all) : v.node ∈ laneIds x :=
  List.mem_append_right _ (List.mem_map_of_mem mv)

theorem loc_key (mv : v ∈ x.all) : v.addr ∈ laneIds x :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem mv))

theorem cache_key (mv : v ∈ x.all) : v.cache ∈ laneIds x :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mv))

def demoted (p v : Loc) := if v = p then lowerLoc v else v

theorem demoted_node (p v : Loc) : (demoted p v).node = v.node := by
  unfold demoted;split <;> rfl

theorem demoted_tagged (gr : Graph x r old) (mp : p ∈ x.all)
    {j : PointerBridgeSearch.Links} (sub : vs ⊆ x.all) (chain : Tagged w vs j)
    {row : Row} (lk : w.lookup p.node = some row) :
    ∃ jump, Tagged (lowerRows w p row) (vs.map (demoted p)) jump := by
  apply map_lane chain _ (demoted_node p)
  intro v m l r a b rd
  unfold demoted
  split
  next eq =>
    subst v
    obtain rfl := Option.some.inj (lk.symm.trans rd)
    rw [lowerRows,Finmap.lookup_insert]
    congr 1
    funext i;fin_cases i <;> rfl
  next ne =>
    rw [lowerRows,Finmap.lookup_insert_of_ne _ (mt (nodeInj gr (sub m) mp).mp ne),
      Finmap.lookup_insert_of_ne _ (node_apart gr mp (sub m)).2.symm,rd]

theorem demoted_live (live : LiveGraph x r old h base) (log : ReleaseLog x h base ∅ k tab dead)
    (mp : p ∈ x.all) (mv : v ∈ x.all) {s : Store R_win 10} {row : Row}
    (cache : ∃ q, w.lookup v.cache = some q ∧ q 6 = .ptr v.addr)
    (index : IndexedLoc w v (scrubIncident s (tab v))) :
    Live (lowerRows w p row) (demoted p v) := by
  have off := (tag_index_off live log ((tag_incident live log mv).trans_ne (by simp))).1
  obtain ⟨q,lk,addr⟩ := cache
  obtain ⟨u,rd,inc,cut⟩ := index.loc
  have loc : (lowerRows w p row).lookup v.addr = some u := by
    rw [lowerRows,Finmap.lookup_insert_of_ne _ (node_apart live.graph mv mp).1,
      Finmap.lookup_insert_of_ne _ (live.graph.separate mv mp).1,rd]
  have rec_ : (lowerRows w p row).lookup (tab v).addr =
      some (incidentRow (scrubIncident s (tab v))) := by
    rw [lowerRows,Finmap.lookup_insert_of_ne _ (show (tab v).addr ≠ p.node from
      fun e => off (e.symm ▸ node_key mp)),Finmap.lookup_insert_of_ne _
      (show (tab v).addr ≠ p.cache from fun e => off (e.symm ▸ cache_key mp))]
    exact index.record
  unfold demoted
  split
  next eq =>
    subst v
    refine ⟨⟨cached (lowerLoc p),?_,rfl⟩,scrubIncident s (tab p),⟨_,loc,inc,cut⟩,rec_⟩
    change (lowerRows w p row).lookup p.cache = _
    rw [lowerRows,Finmap.lookup_insert_of_ne _ (node_apart live.graph mp mp).2,Finmap.lookup_insert]
  next ne =>
    refine ⟨⟨q,?_,addr⟩,scrubIncident s (tab v),⟨_,loc,inc,cut⟩,rec_⟩
    rw [lowerRows,Finmap.lookup_insert_of_ne _ (node_apart live.graph mv mp).2,
      Finmap.lookup_insert_of_ne _ ((live.graph.separate mv mp).2 ne).2,lk]

end TaggedLane

end DCH.Unified.Merger.DisjointCoreWindow
