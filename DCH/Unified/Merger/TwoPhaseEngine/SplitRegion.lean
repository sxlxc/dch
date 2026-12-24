module
public import DCH.Unified.Merger.TwoPhaseEngine.CandidateLayout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreTwoPhase CertRefine ColumnRay
open TieBookWrapper (Heap Split)
open scoped Classical

variable {s t : State} {f g h : Heap} {xs : List ℕ} {z : SiteData}
  {p q a d w : Word} {l r : ColumnRay.Shot} {i : ℕ}

theorem Region.erase (live : Region h f (i::xs)) : Region (h.erase i) f xs := by
  obtain ⟨off,nd⟩ := List.nodup_cons.mp live.unique
  have free := live.free i List.mem_cons_self
  refine ⟨nd,fun _ m => live.free _ (.tail _ m),?_,?_⟩
  · intro j
    rw [Finmap.mem_erase,live.domain,List.mem_cons]
    by_cases eq : j = i
    · simp [eq,off,free]
    simp [eq]
  intro j row rd
  rw [Finmap.lookup_erase_ne (show j ≠ i from fun e => free (e ▸ Finmap.mem_of_lookup_eq_some rd))]
  exact live.keep _ _ rd

/-- Separate the frame surviving the pop, removal of the old tree and
release of the parent header. All non-storage descriptors survive. -/
theorem Region.parent (live : Region h f (z.ids ++ xs))
    (head : h.lookup z.addr = some (siteRow z p q a d w))
    (sp : Split (h.insert z.addr (siteRow z p q a d)) z.storage g) :
    Region (g.erase z.addr) f (descriptors z ++ xs) ∧
    ∀ j ∈ descriptors z ++ xs, (g.erase z.addr).lookup j = h.lookup j := by
  rw [site_parts,List.cons_append,List.append_assoc] at live
  have off := live.free _ List.mem_cons_self
  have core := live.update (g:=h.insert z.addr (siteRow z p q a d))
    (by rw [keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some head))])
    (fun j m => Finmap.lookup_insert_of_ne _ (fun e => off (e ▸ m)))
  have cell : z.addr ∈ g := by
    have mem :
      z.addr ∈ h.insert z.addr (siteRow z p q a d) := Finmap.mem_insert.mpr (.inl rfl)
    rw [sp.eq,Finmap.mem_union] at mem
    exact mem.resolve_left (fun m => (List.nodup_cons.mp live.unique).1
      (List.mem_append_right _ (List.mem_append_left _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr m)))))
  have new := core.erase.swap.pop (swapSplit ((swapSplit sp).erase cell))
  refine ⟨new,?_⟩
  intro j m
  have ne : j ≠ z.addr := fun e => (List.nodup_cons.mp core.unique).1 (by
    rw [←e];rcases List.mem_append.mp m with m|m
    · exact List.mem_append_left _ m
    exact List.mem_append_right _ (List.mem_append_right _ m))
  obtain ⟨row,lk⟩ := Finmap.mem_iff.mp ((new.domain j).mpr (.inl m))
  rw [Finmap.lookup_erase_ne ne] at lk ⊢
  exact lk.trans (((swapSplit sp).read lk).symm.trans (Finmap.lookup_insert_of_ne _ ne))

namespace Refine
def freshRows (l r : ColumnRay.Shot) :=
  l.cells true ++ r.cells false ++ l.site.storage.keys.toList ++ r.site.storage.keys.toList

theorem Allocation.region (alloc : Allocation g h z i l r)
    (base : Region (g.erase z.addr) f xs) : Region h f (freshRows l r ++ xs) := by
  obtain ⟨u,b,c,p,q,v,w,sp,dis,x,y,t,piv,prev,_,j,k,o,_,_,_,hx,ht,right,left,rfl,rfl⟩ := alloc
  obtain ⟨db,dc⟩ := rows_disjoint_union_left.mp sp.sep
  have first := base.push (show Split (c ∪ g.erase z.addr) c (g.erase z.addr) from ⟨rfl,dc⟩)
  have mid := first.push (show Split x.heap b (c ∪ g.erase z.addr) from
    ⟨by rw [hx,sp.eq,Finmap.union_assoc],rows_disjoint_union_right.mpr ⟨dis,db⟩⟩)
  have east : Region y.heap f (o::k::j::(b.keys.toList ++ (c.keys.toList ++ xs))) := by
    rw [right.heap]
    exact ((mid.insert right.fresh _).insert right.freshBound _).insert right.freshHeader
      (Divide.row false x (Divide.child false (dropSite z i c q w) (Divide.pending false piv prev j k) o))

  rw [←ht,left.heap]
  simp only [freshRows,Shot.cells,childShot,Shot.bound,DisjointCoreFront.boundary,Divide.child,Divide.pending,
    Divide.edge,takeSite,dropSite,ite_true,Bool.false_eq_true,ite_false,List.append_assoc,
    List.cons_append,List.nil_append]
  exact ((east.insert left.fresh _).insert left.freshBound _).insert left.freshHeader _

end Refine
end DCH.Unified.Merger.TwoPhaseEngine
