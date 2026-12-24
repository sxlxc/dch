module
public import DCH.Unified.Merger.DisjointCoreWindow.LowerFrame
public import DCH.Unified.Merger.DisjointCoreWindow.ResidentSites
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

open SymbolicApply Scrubbing TaggedLane Filter
open DCH.JoinDelete.Physical (Directory)

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b : Bool} {p : Point} {xs : List Point} {h f w saved : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {tab : IncidentTable}
variable {z y : Store R_win 10} {core g : Heap} {gone : Finset Cut}

open WindowQueue

theorem lower_queue
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (post : Lowered x a lo hi (scrubIncident v (tab a.pivot)) s t w g) :
    QueueInput x t g := by
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨_,_,_,_,_,_,_,live,log,idx,det,_,_,_,_,_,cert,_⟩ := st.history
  have same := lower_ports st post
  have sel (i) := (lower_selection st post i).trans (st.stage.selection i)
  constructor
  · intro q m
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    obtain ⟨mu,hit⟩ := (extracted_iff sel).mp mu
    have mp := inAll (anchor_lane prep.near (by simp : a.pivot ∈ [lo,a.pivot,hi]))
    exact ready_rows (flip:=true) live log idx det mp (post.outside mp) mu (fun o own =>
      Finset.mem_image.mpr ⟨o,owned_damage live.graph cert mu own hit,rfl⟩)
  · have nd := ArchivePath.unique live.graph
    rw [both_eq] at nd
    rw [queue_addresses]
    exact (List.filter_sublist.map _).nodup nd
  · intro j mj
    rcases port_input st.stage _ mj with nil|⟨i,m,rd⟩
    · exact .inl ((same j mj).trans nil)
    rw [both_eq] at m
    obtain ⟨u,n,rfl⟩ := List.mem_map.mp m
    have hit := (port_selection (s:=t) u.addr).mp (List.mem_map.mpr ⟨j,mj,(same j mj).trans rd⟩)
    rw [queue_addresses]
    exact .inr ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨n,decide_eq_true hit⟩),
      (same j mj).trans rd⟩
  rw [queue_addresses]
  intro i m
  obtain ⟨u,n,rfl⟩ := List.mem_map.mp m
  exact (port_selection _).mpr (of_decide_eq_true (List.mem_filter.mp n).2)

theorem lower_contents
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (post : Lowered x a lo hi (scrubIncident v (tab a.pivot)) s t w g) :
    ∃ old, Graph x r old ∧ Contents x old g := by
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨old,_,_,_,_,_,_,live,log,idx,det,_⟩ := st.history
  have mp := inAll (anchor_lane prep.near (by simp : a.pivot ∈ [lo,a.pivot,hi]))
  have keep := post.outside mp
  refine ⟨old,live.graph,?_⟩
  intro i m
  obtain ⟨pos,off,sites⟩ := content_off live.graph m
  have key : i ∈ old := by
    rw [← Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
    exact .tail _ (List.mem_append_right _ pos)
  have fresh : i ∉ (damageOwners x lo a.pivot hi).image OwnerRec.addr := by
    intro hit
    obtain ⟨o,mo,rfl⟩ := Finset.mem_image.mp hit
    obtain ⟨d,md,eq⟩ := List.mem_filterMap.mp (owners_mem mo)
    exact off (List.mem_flatMap.mpr ⟨d,md,by simp [controlKeys,eq]⟩)
  have root : i ≠ r := fun e => (List.nodup_cons.mp live.graph.unique).1
    (List.mem_append_right _ (e ▸ pos))
  have away : OutsideLane x i := fun hit =>
    (List.nodup_append.mp (List.nodup_cons.mp live.graph.unique).2).2.2 _
      (List.mem_append_left _ hit) _ pos rfl
  have tag := tag_site live log pos
  have diff : i ≠ (tab a.pivot).addr := by
    intro e;rw [e,tag_incident live log mp] at tag;contradiction
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp key
  have before := log.untouched live key fresh (fun d md _ _ _ e =>
    sites (by rw [both_eq,e];exact List.mem_map_of_mem md))
  have lk := (det.same _ root sites).trans ((idx.other _ tag).trans
    (before.trans (Placement.internal live.graph live.placed (.inr pos) rd)))
  have last := (keep _ (Finmap.mem_of_lookup_eq_some lk) away (.inr diff)).trans lk
  exact last.trans rd.symm

theorem lower_indices
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (post : Lowered x a lo hi (scrubIncident v (tab a.pivot)) s t w g)
    (sp : Split t.heap g (saved ∪ f)) : Indices x b true a r ∅ t g := by
  obtain ⟨idx,_,ready⟩ := lower_frame st post
  refine ⟨fun d => ?_,fun d c m => ?_,tab,?_⟩
  · simpa [retainedCuts,cleanedCuts] using ready.both d
  · obtain ⟨_,_,_,perm⟩ := idx.shortcut d c (retained_mem.mp m).1
    exact perm
  intro d q m n
  obtain ⟨u,e,rd,rest⟩ := idx.incident d q m n
  exact ⟨u,e,sp.read rd,rest⟩

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
