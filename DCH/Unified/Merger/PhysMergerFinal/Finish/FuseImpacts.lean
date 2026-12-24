module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseHitKeys
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Fuse
open DisjointCoreCreate
open Relabel (loc)
variable {x dst : Data} {root : ℕ} {h g base : Heap} {tab : IncidentTable}
  {u v : Loc} {d b : Bool} {z : SiteData} {e : BoundRec} {q : Line}

namespace Relabeled
variable (a : Relabeled x dst)

variable {old now : Loc → Loc → Prop}

theorem hits_iff (aux : e.stored x h)
    (change : ∀ l r, x.hitPoint l → x.hitPoint r →
      (now (loc a.tags l) (loc a.tags r) ↔ old l r)) :
    (Incident.bound a.tags e).hits now ↔ e.hits old := by
  constructor
  · rintro ⟨kind,_,ml,_,mp,_,mq,edge⟩
    obtain ⟨l,hit,rfl⟩ := Option.map_eq_some_iff.mp ml
    obtain ⟨p,pl,rfl⟩ := Option.map_eq_some_iff.mp mp
    obtain ⟨q,ql,rfl⟩ := Option.map_eq_some_iff.mp mq
    obtain ⟨_,_,_,low,high⟩ := aux.2.2 _ hit
    exact ⟨kind,_,hit,_,pl,_,ql,(change p q (low.point _ pl) (high _ ql)).mp edge⟩
  rintro ⟨kind,l,hit,p,pl,q,ql,edge⟩
  obtain ⟨_,_,_,low,high⟩ := aux.2.2 _ hit
  exact ⟨kind,Incident.line a.tags l,by simp [Incident.bound,show e.line = some l from hit],
    loc a.tags p,by simp [Incident.line,show l.hitA = some p from pl],
    loc a.tags q,by simp [Incident.line,show l.hitB = some q from ql],
    (change p q (low.point _ pl) (high _ ql)).mpr edge⟩

theorem archive_hits (res : Resident x h d)
    (change : ∀ l r, x.hitPoint l → x.hitPoint r →
      (now (loc a.tags l) (loc a.tags r) ↔ old l r)) :
    hitList (dst.archive d) now = hitList (x.archive d) old := by
  rw [a.archive,hitList,hitList,List.flatMap_map]
  apply List.flatMap_congr
  intro z mz
  obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mz
  obtain ⟨_,lo,hi,_⟩ := res.rows i lt
  simp only [Incident.site,List.filterMap_nil,List.filterMap_cons,
    a.hits_iff lo change,a.hits_iff hi change]

theorem segment_hits (live : LiveGraph x root base g tab) (b : Bool) (v : Loc)
    (m : v ∈ dst.lane b) :
    (a.table tab v).hitSites.read.Perm (hitList (dst.archive (!b)) (dst.segment b v)) := by
  rw [a.lane] at m
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
  rw [a.read live.graph (by cases b; exact List.mem_append_left _ mw;exact List.mem_append_right _ mw),
    a.archive_hits (live.graph.resident (!b)) (fun _ _ => a.edge_iff live.graph mw)]
  exact live.hits.segment _ _ mw

theorem cut_hits (live : LiveGraph x root base g tab) {c : Cut} (m : c ∈ x.cuts b) :
    (Relabel.cut a.tags c).hitSites.read.Perm (hitList (dst.archive (!b)) (Relabel.cut a.tags c).edge) := by
  rw [a.archive_hits (live.graph.resident (!b)) (fun _ _ => a.cut_iff live.graph m)]
  exact live.hits.shortcut _ _ m

end Relabeled
end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
