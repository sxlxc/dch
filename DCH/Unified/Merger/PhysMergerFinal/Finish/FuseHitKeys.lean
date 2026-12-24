module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRecords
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

def ends (cs : List Cut) := cs.flatMap (fun c => [c.left,c.right])

theorem end_keys (cs : List Cut) :
    ((ends cs).map Loc.cache).Sublist (cs.flatMap Cut.ids) := by
  induction cs with
  | nil => exact .slnil
  | cons c cs ih =>
    change ((c.left::c.right::ends cs).map Loc.cache).Sublist
      (c.addr::c.left.cache::c.right.cache::cs.flatMap Cut.ids)
    exact .cons _ (.cons_cons _ (.cons_cons _ ih))

theorem on_list (m : x.hitPoint v) : v ∈ x.all ++ ends (x.cuts false ++ x.cuts true) := by
  rcases m with mv | ⟨c,mc,rfl|rfl⟩
  · exact List.mem_append_left _ mv
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,mc,by simp⟩)
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,mc,by simp⟩)

theorem key_inj (graph : Graph x root base) (mu : x.hitPoint u) (mv : x.hitPoint v)
    (eq : u.cache = v.cache) : u = v := by
  refine List.inj_on_of_nodup_map (f:=Loc.cache) ?_ (on_list mu) (on_list mv) eq
  rw [List.map_append]
  apply (List.Sublist.append (List.Sublist.refl _) (end_keys _)).nodup
  have nd := (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).1
  exact ((List.Sublist.append ((List.sublist_append_right _ _).trans
    (List.sublist_append_left _ _)) (List.Sublist.refl _))).nodup nd

theorem injective_hit (graph : Graph x root base) (mu : x.hitPoint u) (mv : x.hitPoint v)
    (eq : loc a.tags u = loc a.tags v) : u = v := by
  have key := congrArg Loc.cache eq
  exact key_inj graph mu mv key

theorem any_point (m : v ∈ x.lane d) : x.hitPoint v :=
  .inl (by cases d;exact List.mem_append_left _ m;exact List.mem_append_right _ m)

theorem edge_iff (graph : Graph x root base) (m : v ∈ x.lane b)
    {l r : Loc} (ml : x.hitPoint l) (mr : x.hitPoint r) :
    dst.segment b (loc a.tags v) (loc a.tags l) (loc a.tags r) ↔ x.segment b v l r := by
  constructor
  · rintro ⟨eq,ps,qs,hp⟩
    rw [a.lane] at hp
    obtain ⟨pre,t,cut,_,rem⟩ := List.map_eq_append_iff.mp hp
    obtain ⟨p,t',rfl,pe,rem'⟩ := List.map_eq_cons_iff.mp rem
    obtain ⟨q,post,rfl,qe,_⟩ := List.map_eq_cons_iff.mp rem'
    have mp : p ∈ x.lane b := by simp [cut]
    have mq : q ∈ x.lane b := by simp [cut]
    have ep := a.injective_hit graph (any_point mp) ml pe
    have eq' := a.injective_hit graph (any_point mq) mr qe
    exact ⟨a.injective_hit graph ml (any_point m) eq,pre,post,by rw [←ep,←eq',cut]⟩
  rintro ⟨rfl,ps,qs,k⟩
  exact ⟨rfl,ps.map _,qs.map _,by rw [a.lane,k,List.map_append];rfl⟩

theorem cut_iff (graph : Graph x root base) {c : Cut} (m : c ∈ x.cuts b)
    {l r : Loc} (ml : x.hitPoint l) (mr : x.hitPoint r) :
    (Relabel.cut a.tags c).edge (loc a.tags l) (loc a.tags r) ↔ c.edge l r := by
  have mc : c ∈ x.cuts false ++ x.cuts true := by cases b <;> simp [m]
  constructor
  · rintro ⟨p,q⟩
    exact ⟨a.injective_hit graph ml (.inr ⟨_,mc,.inl rfl⟩) p,
      a.injective_hit graph mr (.inr ⟨_,mc,.inr rfl⟩) q⟩
  rintro ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩
end Relabeled
end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
