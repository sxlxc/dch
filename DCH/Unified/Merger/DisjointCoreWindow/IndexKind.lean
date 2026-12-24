module
public import DCH.Unified.Merger.DisjointCoreWindow.ScrubWindow
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

namespace Scrubbing

def cuts (x : Data) := (x.cuts false ++ x.cuts true).map Cut.addr

def tag (x : Data) (tab : IncidentTable) : KindAt := fun i =>
  if i ∈ cuts x then some true else
    if i ∈ incidentIds x.all.toFinset tab then some false else none

variable {x : Data} {r i : ℕ} {h g k : Heap} {a tab : IncidentTable} {dead : Finset ℕ}
  {c : Cut} {d : Bool} {v : Loc}

theorem inCuts (m : c ∈ x.cuts d) : c.addr ∈ cuts x := by
  apply List.mem_map_of_mem
  cases d
  · exact List.mem_append_left _ m
  exact List.mem_append_right _ m

theorem cuts_old (graph : Graph x r h) (m : i ∈ cuts x) : i ∈ h := by
  rw [← Finmap.mem_keys,graph.cover,List.mem_toFinset]
  exact .tail _ (List.mem_append_left _ (List.mem_append_right _ ((Cut.addr_sub _).subset m)))

theorem tag_old (live : LiveGraph x r h g a) (log : ReleaseLog x g a ∅ k tab dead)
    (m : i ∈ h) (off : i ∉ cuts x) : tag x tab i = none := by
  have ne : i ∉ incidentIds x.all.toFinset tab := by
    intro e
    obtain ⟨w,mw,rfl⟩ := Finset.mem_image.mp e
    exact log.fresh live _ (List.mem_toFinset.mp mw) m
  simp [tag,off,ne]

theorem tag_incident (live : LiveGraph x r h g a) (log : ReleaseLog x g a ∅ k tab dead)
    (mv : v ∈ x.all) : tag x tab (tab v).addr = some false := by
  have ne := mt (cuts_old (i:=(tab v).addr) live.graph) (log.fresh live _ mv)
  have m : (tab v).addr ∈ incidentIds x.all.toFinset tab :=
    Finset.mem_image_of_mem _ (List.mem_toFinset.mpr mv)
  simp [tag,ne,m]

theorem tag_lane (live : LiveGraph x r h g a) (log : ReleaseLog x g a ∅ k tab dead)
    (m : i ∈ ArchivePath.laneIds x) : tag x tab i = none := by
  apply tag_old live log
  · rw [← Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
    exact .tail _ (List.mem_append_left _ (List.mem_append_left _ m))
  intro e
  exact (List.nodup_append.mp (List.nodup_append.mp
    (List.nodup_cons.mp live.graph.unique).2).1).2.2 _ m _ ((Cut.addr_sub _).subset e) rfl

theorem tag_site (live : LiveGraph x r h g a) (log : ReleaseLog x g a ∅ k tab dead)
    (m : i ∈ x.both.flatMap SiteData.ids) : tag x tab i = none := by
  apply tag_old live log
  · rw [← Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
    exact .tail _ (List.mem_append_right _ m)
  intro e
  exact (List.nodup_append.mp (List.nodup_cons.mp live.graph.unique).2).2.2 _
    (List.mem_append_right _ ((Cut.addr_sub _).subset e)) _ m rfl

theorem cut_after (live : LiveGraph x r h g a) (log : ReleaseLog x g a ∅ k tab dead)
    (m : c ∈ x.cuts d) : ∃ before tail, k.lookup c.addr = some (cutRow c before tail) := by
  have sp : Split g g ∅ := ⟨Finmap.union_empty.symm,rows_disjoint_comm (TieBookWrapper.emptySep _)⟩
  obtain ⟨before,tail,lk⟩ := live_cut_row live sp m
  have sep := (List.nodup_append.mp (List.nodup_cons.mp live.graph.unique).2).2.2
  have off (z) (n : z ∈ x.both) (j) (mj : j ∈ z.ids) :=
    sep _ (List.mem_append_right _ ((Cut.addr_sub _).subset (inCuts m))) j (List.mem_flatMap.mpr ⟨z,n,mj⟩)
  refine ⟨before,tail,(log.untouched live (cuts_old live.graph (inCuts m)) ?_
    (fun z n _ _ _ => off z n _ (by simp [SiteData.ids]))).trans lk⟩
  induction log with
  | start => simp
  | add _ n e _ ih =>
    exact fun q => (Finset.mem_insert.mp q).elim (off _ n _ (by simp [SiteData.ids,e])) ih

theorem point_after (live : LiveGraph x r h g a) (log : ReleaseLog x g a ∅ k tab dead)
    (m : c ∈ x.cuts d) (e : v = c.left ∨ v = c.right) :
    k.lookup v.cache = some (cutPointRow v.point) ∧ tag x tab v.cache = none := by
  have n : v.cache ∈ (x.cuts false ++ x.cuts true).flatMap Cut.ids :=
    List.mem_flatMap.mpr ⟨_,Cut.both m,by rcases e with rfl|rfl <;> simp [Cut.ids]⟩
  have rd : h.lookup v.cache = some (cutPointRow v.point) :=
    e.elim (fun eq => eq.symm ▸ (cut_ends live.graph m).1)
      (fun eq => eq.symm ▸ (cut_ends live.graph m).2)
  have mem := Finmap.mem_of_lookup_eq_some rd
  have sep := (List.nodup_append.mp (List.nodup_cons.mp live.graph.unique).2).2.2
  have off (z) (mz : z ∈ x.both) (j) (mj : j ∈ z.ids) :=
    sep _ (List.mem_append_right _ n) j (List.mem_flatMap.mpr ⟨z,mz,mj⟩)
  refine ⟨(log.untouched live mem ?_ (fun z mz _ _ _ => off z mz _ (by simp [SiteData.ids]))).trans
    (live.cut_keep n rd),tag_old live log mem ?_⟩
  · induction log with
    | start => simp
    | add _ mz eq _ ih =>
      exact fun q => (Finset.mem_insert.mp q).elim (off _ mz _ (by simp [SiteData.ids,eq])) ih
  intro hit
  obtain ⟨u,mu,eq⟩ := List.mem_map.mp hit
  obtain ⟨b,mb⟩ : ∃ b, u ∈ x.cuts b :=
    (List.mem_append.mp mu).elim (fun q => ⟨false,q⟩) (fun q => ⟨true,q⟩)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mb
  have lk := ((live.graph.lanes b).cut i hi).2.2
  rw [← eq] at rd
  exact Cut.no_ptr (j:=0) (a:=(x.cuts b)[i].left.cache)
    (congrFun (Option.some.inj (rd.symm.trans lk)) 0)

end Scrubbing

end DCH.Unified.Merger.DisjointCoreWindow
