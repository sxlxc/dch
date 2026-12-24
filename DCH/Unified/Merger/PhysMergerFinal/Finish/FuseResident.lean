module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseImpacts
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSafe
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

variable {gone : List Cut} {c : Cut}
structure Retained (a : Relabeled x dst) (gone : List Cut) : Prop where
  keep : ∀ b, ∀ c ∈ x.cuts b, c ∉ gone → Relabel.cut a.tags c ∈ dst.cuts b
  from_old : ∀ b, ∀ c ∈ dst.cuts b,
    (∃ u ∈ x.cuts b, Relabel.cut a.tags u = c) ∨ c.hitSites = noHits

theorem keep_point (p : a.Retained gone) (m : x.hitPoint v)
    (safe : ∀ c ∈ gone, v ≠ c.left ∧ v ≠ c.right) : dst.hitPoint (loc a.tags v) := by
  rcases m with m | ⟨k,m,eq⟩
  · exact .inl (a.mem_all m)
  have off : k ∉ gone := fun n => eq.elim (safe k n).1 (safe k n).2
  have mk : Relabel.cut a.tags k ∈ dst.cuts false ++ dst.cuts true :=
    (List.mem_append.mp m).elim (fun l => List.mem_append_left _ (p.keep _ _ l off))
      (fun r => List.mem_append_right _ (p.keep _ _ r off))
  exact .inr ⟨_,mk,eq.imp (congrArg (loc a.tags)) (congrArg (loc a.tags))⟩

theorem keep_source (p : a.Retained gone) (m : x.hitSource q)
    (safe : ∀ c ∈ gone, ClearOf q c) : dst.hitSource (Incident.line a.tags q) := by
  rcases m with ⟨nil,n⟩ | ⟨k,m,route,eq⟩
  · refine .inl ⟨nil,?_⟩
    intro w mw
    obtain ⟨v,mv,rfl⟩ := Option.map_eq_some_iff.mp mw
    exact a.mem_all (n _ mv)
  have off : k ∉ gone := fun n => (safe k n).1 route
  have mk : Relabel.cut a.tags k ∈ dst.cuts false ++ dst.cuts true :=
    (List.mem_append.mp m).elim (fun l => List.mem_append_left _ (p.keep _ _ l off))
      (fun r => List.mem_append_right _ (p.keep _ _ r off))
  refine .inr ⟨_,mk,route,?_⟩
  intro w mw
  obtain ⟨v,mv,rfl⟩ := Option.map_eq_some_iff.mp mw
  exact (eq _ mv).imp (congrArg (loc a.tags)) (congrArg (loc a.tags))

theorem stored (p : a.Retained gone) (m : e.stored x h)
    (safe : ∀ l ∈ e.line, ∀ c ∈ gone, ClearOf l c)
    (bound : g.lookup e.addr = h.lookup e.addr)
    (lines : ∀ l ∈ e.line, g.lookup l.addr = h.lookup l.addr) :
    (Incident.bound a.tags e).stored dst g := by
  refine ⟨a.mem_all m.1,?_,?_⟩
  · rw [Incident.boundRow_eq]; exact bound.trans m.2.1
  intro w mw
  obtain ⟨l,ml,rfl⟩ := Option.map_eq_some_iff.mp mw
  obtain ⟨la,lb,read,src,endpts⟩ := m.2.2 _ ml
  refine ⟨a.mem_all la,a.mem_all lb,?_,a.keep_source p src (safe _ ml),?_⟩
  · simpa [Incident.line,lineRow,Option.map_map,Function.comp_def,loc] using (lines _ ml).trans read
  intro u mu
  obtain ⟨v,mv,rfl⟩ := Option.map_eq_some_iff.mp mu
  exact a.keep_point p (endpts _ mv) (fun _ n => (safe _ ml _ n).2.2 _ mv)

theorem key_order {ks : List ℝ} {ys : List Loc}
    (ok : ks.Forall₂ (fun k v => v.virtual = false → k = v.point.pt.1) ys) :
    ks.Forall₂ (fun k v => v.virtual = false → k = v.point.pt.1) (ys.map (loc a.tags)) := by
  induction ok with
  | nil => exact .nil
  | cons h _ ih => exact .cons h ih

theorem resident (p : a.Retained gone) (safe : SafeLines x gone)
    (res : Resident x h b)
    (same : ∀ z ∈ x.archive b, ∀ i ∈ z.ids, g.lookup i = h.lookup i) :
    Resident dst g b := by
  have refs : (dst.archive b).map SiteData.addr = (x.archive b).map SiteData.addr := by
    rw [a.archive,List.map_map];rfl
  constructor
  · intro i hi
    have lt : i < (x.archive b).length := by simpa [a.archive] using hi
    obtain ⟨lk,lo,hi_,closed,owners⟩ := res.rows i lt
    have sep := same _ (List.getElem_mem lt)
    dsimp only
    have at_ : (dst.archive b)[i] = Incident.site a.tags (x.archive b)[i] := by
      simp [a.archive]
    rw [refs,at_,Incident.siteRow_eq]
    refine ⟨(sep (x.archive b)[i].addr (by simp [SiteData.ids])).trans lk,
      a.stored p lo (safe b _ (List.getElem_mem lt) _ (by simp)) (sep _ (by simp [SiteData.ids])) ?_,
      a.stored p hi_ (safe b _ (List.getElem_mem lt) _ (by simp)) (sep _ (by simp [SiteData.ids])) ?_,
      closed,?_⟩
    · intro q mq
      exact sep _ (by simp [SiteData.ids,show (x.archive b)[i].lo.line = some q from mq])
    · intro q mq
      exact sep _ (by simp [SiteData.ids,show (x.archive b)[i].hi.line = some q from mq])
    intro z mz
    obtain ⟨o,mo,rfl⟩ := Option.map_eq_some_iff.mp mz
    obtain ⟨rd,l,r,s,t⟩ := owners _ mo
    exact ⟨(sep o.addr (by simp [SiteData.ids,mo])).trans rd,
      a.mem_all l,a.mem_all r,a.mem_all s,a.mem_all t⟩
  · intro z mz
    rw [a.archive] at mz
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mz
    exact a.key_order (res.keyOrder _ mw)
  intro z mz
  rw [a.archive] at mz
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mz
  obtain ⟨sub,len,tree,stored,head⟩ := res.trees _ mw
  rw [Incident.entries,a.lane]
  refine ⟨sub.map _,?_,tree,?_,head⟩
  · simpa only [Incident.site,List.length_map] using len
  intro i row rd
  have ke : i ∈ w.storage.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  exact (same _ mw _ (by simp [SiteData.ids,ke])).trans (stored _ _ rd)

end Relabeled
end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
