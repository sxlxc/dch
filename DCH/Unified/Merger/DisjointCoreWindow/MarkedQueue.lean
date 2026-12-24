module
public import DCH.Unified.Merger.DisjointCoreWindow.MarkedLanes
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

theorem marked_queue
    (st : CleanState D r I K u cost b p pkt h f x a lo hi v s w saved tab)
    (post : AfterLink x a lo hi xs s t (scrubIncident v (tab a.pivot)) w (saved ∪ f))
    (sp : Split t.heap core (retained x a ∪ (saved ∪ f))) (clip : Clipped r x b gone t z core g) :
    QueueInput x z g := by
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨_,_,_,_,_,_,_,live,log,idx,det,_,_,_,_,_,cert,_⟩ := st.history
  obtain ⟨_,link⟩ := post.linked
  obtain ⟨y,part,keep⟩ := marked_outside link prep.near
  have same (j) (mj : j ∈ sitePorts) : (windowBank z).reg j = (windowBank v).reg j := by
    have high : ∀ j ∈ sitePorts, 24 ≤ j.val ∧ j ≠ 34 := by decide
    exact (clip.regs j).trans ((post.reload _ (high j mj).1 (high j mj).2).trans
      (st.regs j (ports_safe _ mj)))
  have sel (i) := ((keep_selected (s:=z) (v:=t) (fun j _ => clip.regs j) i).trans
    (selection_after st post i)).trans (st.stage.selection i)
  constructor
  · intro q m
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    obtain ⟨mu,hit⟩ := (extracted_iff sel).mp mu
    have mp := inAll (anchor_lane prep.near (by simp : a.pivot ∈ [lo,a.pivot,hi]))
    have ready := ready_rows (flip:=false) live log idx det mp keep mu (fun o own =>
      Finset.mem_image.mpr ⟨o,owned_damage live.graph cert mu own hit,rfl⟩)
    have move {i} (pos : i ∈ u.ids) {row : Row} (rd : y.lookup i = some row) :
        g.lookup i = some row := (clip.site live.graph
      (List.mem_flatMap.mpr ⟨u,mu,pos⟩)).trans (unframe sp (part.read rd)
        (part.sep _ (Finmap.mem_of_lookup_eq_some rd)))
    obtain ⟨l,r,rd⟩ := ready.header
    refine ⟨⟨l,r,move (by simp [unowned,SiteData.ids]) rd⟩,fun d md => move ?_ (ready.bounds d md)⟩
    simp [unowned] at md
    rcases md with rfl|rfl <;> simp [SiteData.ids]
  · have nd := ArchivePath.unique live.graph
    rw [both_eq] at nd
    rw [queue_addresses]
    exact (List.filter_sublist.map _).nodup nd
  · intro j mj
    rcases port_input st.stage _ mj with nil|⟨i,m,rd⟩
    · exact .inl ((same j mj).trans nil)
    rw [both_eq] at m
    obtain ⟨u,n,rfl⟩ := List.mem_map.mp m
    have hit := (port_selection (s:=z) u.addr).mp (List.mem_map.mpr ⟨j,mj,(same j mj).trans rd⟩)
    rw [queue_addresses]
    exact .inr ⟨_,List.mem_map_of_mem (List.mem_filter.mpr ⟨n,decide_eq_true hit⟩),
      (same j mj).trans rd⟩
  rw [queue_addresses]
  intro i m
  obtain ⟨u,n,rfl⟩ := List.mem_map.mp m
  exact (port_selection _).mpr (of_decide_eq_true (List.mem_filter.mp n).2)

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
