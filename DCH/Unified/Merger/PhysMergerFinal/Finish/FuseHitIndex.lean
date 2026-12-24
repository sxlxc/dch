module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRetained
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

theorem no_new_hit (p : a.Retained gone) (st : Chord.State dst root g)
    (mc : c ∈ dst.cuts d) (fresh : ¬∃ k ∈ x.cuts d, Relabel.cut a.tags k = c)
    (aux : e.stored x h) (safe : ∀ l ∈ e.line, ∀ c ∈ gone, ClearOf l c) :
    ¬ (Incident.bound a.tags e).hits c.edge := by
  rintro ⟨_,_,ml,_,mv,_,_,eq,_⟩
  obtain ⟨l,ml',rfl⟩ := Option.map_eq_some_iff.mp ml
  obtain ⟨v,mv',rfl⟩ := Option.map_eq_some_iff.mp mv
  obtain ⟨_,_,_,src,_⟩ := aux.2.2 _ ml'
  rcases src with ⟨_,every⟩|⟨k,mk,route,place⟩
  · have mark := a.mem_all (every _ mv')
    rcases List.mem_append.mp mark with l|r
    · exact (away_cache (b:=false) st mc l).1 eq
    exact (away_cache (b:=true) st mc r).1 eq
  have off : k ∉ gone := fun n => (safe _ ml' _ n).1 route
  have use : ∃ b, k ∈ x.cuts b :=
    (List.mem_append.mp mk).elim (fun l => ⟨false,l⟩) (fun r => ⟨true,r⟩)
  obtain ⟨b,mb⟩ := use
  have sep := cut_disjoint st mc (p.keep b _ mb off)
    (by rintro ⟨rfl,hk⟩;exact fresh ⟨_,mb,hk⟩)
  have yes : (loc a.tags v).cache ∈ (Relabel.cut a.tags k).ids := by
    rcases place _ mv' with h|h <;> simp [h,Cut.ids,Relabel.cut]
  exact (farther sep yes).1 eq

theorem hits (p : a.Retained gone) (st : Chord.State dst root g)
    (safe : SafeLines x gone) (live : LiveGraph x root base h tab) :
    HitIndex dst (a.table tab) := by
  refine ⟨a.segment_hits live,?_⟩
  intro d c mc
  by_cases old : ∃ k ∈ x.cuts d, Relabel.cut a.tags k = c
  · obtain ⟨_,mk,rfl⟩ := old
    exact a.cut_hits live mk
  have empty : hitList (dst.archive (!d)) c.edge = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i mi
    obtain ⟨_,mz,_,ends⟩ := mem_hitList.mp mi
    rw [a.archive] at mz
    obtain ⟨z,mz',rfl⟩ := List.mem_map.mp mz
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mz'
    obtain ⟨_,lo,hi,_⟩ := (live.graph.resident (!d)).rows i lt
    exact ends.elim (a.no_new_hit p st mc old lo (safe _ _ mz' _ (by simp)))
      (a.no_new_hit p st mc old hi (safe _ _ mz' _ (by simp)))
  rw [empty,(p.from_old d _ mc).resolve_left old]
  exact List.Perm.refl _

end Relabeled
end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
