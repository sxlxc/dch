module
public import DCH.Unified.Merger.DisjointCoreWindow.TaggedSegments
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open ArchivePath
namespace TaggedLane

def Live (h : Heap) (v : Loc) := (∃ row, h.lookup v.cache = some row ∧ row 6 = .ptr v.addr) ∧
    ∃ u, IndexedLoc h v u

def FreeOf (h : Heap) (vs : List Loc) (p : Loc) :=
  ∀ v ∈ vs, ∀ row, h.lookup v.node = some row → row 5 ≠ .ptr p.node ∧ row 6 ≠ .ptr p.node

variable {D : Directory} {r cost : ℕ} {I : Inputs} {K : Finset Point} {u : Name}
  {b : Bool} {p : Point} {h f w saved : Heap} {s v : Store R_win 10} {tab : IncidentTable}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc}

theorem old_rows (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab) :
    (∀ d, Tagged w (x.lane d) (x.jump d)) ∧ FreeOf w (x.lane b) a.pivot ∧
    ∀ u ∈ x.all, (∃ row, w.lookup u.cache = some row ∧ row 6 = .ptr u.addr) ∧
      IndexedLoc w u (scrubIncident v (tab u)) := by
  obtain ⟨_,_,_,_,ready,_⟩ := st.stage.history
  obtain ⟨_,_,start,_,iso⟩ := ready.layout
  obtain ⟨old,g,base,k,z,_,_,live,log,idx,det,_⟩ := st.history
  have lane (i) (m : i ∈ laneIds x) : w.lookup i = g.lookup i :=
    (det.same _ (lane_away live.graph _ m).1 (lane_away live.graph _ m).2).trans
      ((idx.other _ (Scrubbing.tag_lane live log m)).trans (log.lane live m))
  have chain (d) : Tagged w (x.lane d) (x.jump d) := by
    refine ⟨(live.graph.lanes d).tagged.toLayout,?_⟩
    intro i hi
    have mem : addr x d i ∈ x.all.map Loc.node := by
      obtain ⟨q,m,e⟩ := List.mem_map.mp (node_mem (x:=x) (b:=d) hi)
      exact List.mem_map.mpr ⟨q,inAll m,e⟩
    exact (lane _ (List.mem_append_right _ mem)).trans (Placement.internal live.graph
      live.placed (.inl mem) ((live.graph.lanes d).tagged.nodeRow _ hi))
  refine ⟨chain,?_,?_⟩
  · intro q mq row lk
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mq
    have lt : i < (path x b).length := by simpa [path_length,nodes] using hi
    have e : addr x b i = (x.lane b)[i].node := at_node hi
    have read := (chain b).nodeRow i lt
    change w.lookup (addr x b i) = _ at read
    rw [e,lk] at read
    have old := (start.graph.lanes b).tagged.nodeRow i lt
    rw [← read] at old
    exact ⟨iso.incoming b i lt _ old false,iso.incoming b i lt _ old true⟩
  intro q mq
  have a₁ : q.addr ∈ laneIds x := List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem mq))
  have a₂ : q.cache ∈ laneIds x := List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem mq))
  refine ⟨⟨_,(lane _ a₂).trans (live.placed.cache _ (List.mem_toFinset.mpr mq)),rfl⟩,?_⟩
  obtain ⟨d,md⟩ : ∃ d, q ∈ x.lane d :=
    (List.mem_append.mp mq).elim (fun m => ⟨false,m⟩) (fun m => ⟨true,m⟩)
  obtain ⟨⟨⟨_,lk,rec_,cut⟩,rd⟩,_⟩ := idx.incident d q md
  have off := (tag_index_off live log (Scrubbing.tag_incident live log mq |>.trans_ne
    (by simp))).2
  exact ⟨⟨_,(det.same _ (lane_away live.graph _ a₁).1 (lane_away live.graph _ a₁).2).trans lk,
    rec_,cut⟩,(det.same _ (fun e => off (.inl e)) (fun e => off (.inr e))).trans rd⟩

end TaggedLane

end DCH.Unified.Merger.DisjointCoreWindow
