module
public import DCH.Unified.Merger.DisjointCoreWindow.OwnerStage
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

structure PivotRows (a : Anchors) (u : IncidentRec) (k : Heap) : Prop where
  loc : k.lookup a.pivot.addr = some (pinned a.row u)
  cache : k.lookup a.pivot.cache = some (cached a.pivot)
  node : ∃ q, k.lookup a.pivot.node = some q ∧ q 3 = a.loSearch ∧ q 4 = a.hiSearch ∧
    q 7 = .ptr a.pivot.addr
  record : k.lookup u.addr = some (incidentRow u)
  distinct : a.pivot.cache ≠ a.pivot.node ∧ a.pivot.addr ≠ a.pivot.node ∧
    a.pivot.addr ≠ a.pivot.cache
  apart : a.pivot.node ≠ u.addr ∧ a.pivot.cache ≠ u.addr ∧ a.pivot.addr ≠ u.addr

variable {x : Data} {r : ℕ} {h g k : Heap} {tab base : IncidentTable}
  {dead : Finset ℕ} {a : Anchors} {b : Bool}

theorem ReleaseLog.lane (log : ReleaseLog x g base ∅ k tab dead)
    (live : LiveGraph x r h g base) {i : ℕ}
    (mi : i ∈ x.all.map Loc.addr ++ x.all.map Loc.cache ++ x.all.map Loc.node) :
    k.lookup i = g.lookup i := by
  have mem : i ∈ h := by
    rw [← Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
    exact .tail _ (List.mem_append_left _ (List.mem_append_left _ mi))
  have sep := (List.nodup_append.mp (List.nodup_cons.mp live.graph.unique).2).2.2
  have off (z) (m : z ∈ x.both) (j) (mj : j ∈ z.ids) :=
    sep _ (List.mem_append_left _ mi) j (List.mem_flatMap.mpr ⟨z,m,mj⟩)
  apply log.untouched live mem _ (fun z m _ _ _ => off z m _ (by simp [SiteData.ids]))
  clear sep
  induction log with
  | start => simp
  | add _ m n _ ih =>
    exact fun e => (Finset.mem_insert.mp e).elim (off _ m _ (by simp [SiteData.ids,n])) ih

theorem ReleaseLog.pivot (log : ReleaseLog x g base ∅ k tab dead)
    (live : LiveGraph x r h g base) (loc : Located x b a) :
    PivotRows a (tab a.pivot) k := by
  obtain ⟨i,hi,eq,_⟩ := loc.source
  have mp := inAll (eq ▸ List.getElem_mem hi : a.pivot ∈ x.lane b)
  have rd := readable_after live.graph loc
  have idx := List.mem_toFinset.mpr mp
  have atLoc := log.lane live (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (f:=Loc.addr) mp)))
  have atCache := log.lane live (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (f:=Loc.cache) mp)))
  have atNode := log.lane live (List.mem_append_right _ (List.mem_map_of_mem (f:=Loc.node) mp))
  obtain ⟨q,lk,more⟩ := rd.node
  have apart {i} (mem : i ∈ h) : i ≠ (tab a.pivot).addr :=
    fun e => log.fresh live _ mp (e ▸ mem)
  refine ⟨?_,atCache.trans (live.placed.cache _ idx),
    ⟨q,atNode.trans (Placement.internal live.graph live.placed
      (.inl (List.mem_map_of_mem mp)) lk),more⟩,((log.state live).paths _ mp).record,rd.distinct,
    apart (Finmap.mem_of_lookup_eq_some lk),apart (Finmap.mem_of_lookup_eq_some rd.cache),
    apart (Finmap.mem_of_lookup_eq_some rd.loc)⟩
  rw [atLoc,pinned,(log.static _).1]
  exact live.placed.loc _ idx _ rd.loc

end DCH.Unified.Merger.DisjointCoreWindow
