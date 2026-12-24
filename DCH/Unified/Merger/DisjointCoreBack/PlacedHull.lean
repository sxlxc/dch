module
public import DCH.Unified.Merger.DisjointCoreBack.Contour
public import DCH.Unified.Merger.DisjointCore.Live
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

open DisjointCore DisjointCoreFront

namespace Hull
variable {x y : Data} {h g : Heap} {tab : IncidentTable} {z : Window}
  {v : TieBookWrapper.Data} {ps : List Point} {i j : ℕ} {es : List Edge} {zs : List Job}

theorem updatePlacement (p : Placement h g y.all.toFinset tab) (k : Fin 10) (w : Word)
    (ne : k ≠ 6) (live : i ∈ h) (off : ∀ u ∈ y.all, i ≠ u.cache) :
    Placement (updField h (some i) k w) (updField g (some i) k w) y.all.toFinset tab := by
  have mem (a) : a ∈ updField h (some i) k w ↔ a ∈ h := by
    rw [← Finmap.mem_keys,updField_keys,Finmap.mem_keys]
  refine ⟨by rw [updField_keys,updField_keys,p.keys],
    fun _ m n => p.fresh _ m ((mem _).mp n),p.inj,?_,?_,?_,?_⟩
  · intro u m
    have diff : i ≠ (tab u).addr := fun e => p.fresh _ m (e ▸ live)
    rw [updField_lookup_ne _ _ (mt Option.some.inj diff),p.rows _ m]
  · intro u m r rd
    by_cases e : i = u.addr
    · subst i
      obtain ⟨t,lk⟩ := Finmap.mem_iff.mp live
      rw [updField_lookup_self _ _ lk] at rd
      obtain rfl := Option.some.inj rd
      rw [updField_lookup_self _ _ (p.loc _ m _ lk),pinned,pinned,Function.update_comm ne]
    rw [updField_lookup_ne _ _ (mt Option.some.inj e)] at rd ⊢
    exact p.loc _ m _ rd
  · intro u m
    rw [updField_lookup_ne _ _ (mt Option.some.inj (off _ (List.mem_toFinset.mp m))),p.cache _ m]
  intro a n d
  have eq := p.keep a ((mem _).mp n) d
  by_cases e : i = a
  · subst a
    obtain ⟨t,lk⟩ := Finmap.mem_iff.mp live
    rw [updField_lookup_self _ _ lk,updField_lookup_self _ _ (eq.trans lk)]
  rw [updField_lookup_ne _ _ (mt Option.some.inj e),updField_lookup_ne _ _ (mt Option.some.inj e),eq]

theorem sewPlacement (p : Placement h g y.all.toFinset tab)
    (range : ∀ e ∈ es, ∀ i, i = e.1 ∨ i = e.2 → i ∈ h ∧ ∀ u ∈ y.all, i ≠ u.cache) :
    Placement (sew h es) (sew g es) y.all.toFinset tab := by
  induction es generalizing h g with
  | nil => exact p
  | cons e es ih =>
    have l := range e List.mem_cons_self _ (.inl rfl)
    have r := range e List.mem_cons_self _ (.inr rfl)
    have a := updatePlacement p 9 (.ptr e.2) (by decide) l.1 l.2
    have b := updatePlacement a 8 (.ptr e.1) (by decide)
      (i:=e.2) (by simpa [← Finmap.mem_keys] using r.1) r.2
    apply ih b
    intro q m k n
    simpa [← Finmap.mem_keys] using range q (.tail _ m) k n

theorem publishPlacement (s : Skeleton y z v ps h) (p : Placement h g y.all.toFinset tab) :
    Placement (z.heap v ps h) (z.heap v ps g) y.all.toFinset tab := by
  have live (i) (m : i ∈ y.bodyIds) : i ≠ z.root ∧ i ∈ h := by
    have n := List.mem_toFinset.mpr m
    rwa [← s.inv.keys,Finmap.keys_erase,Finset.mem_erase,Finmap.mem_keys] at n
  have sub (u) (n : u ∈ y.all) := live u.cache (DisjointCoreCreate.refs n).2.1
  have nd := s.inv.simple
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
  obtain ⟨_,lk,_⟩ := s.header 0 (by decide)
  apply updatePlacement _ _ _ (by decide)
    (by rw [← Finmap.mem_keys,domain,Finmap.mem_keys];exact Finmap.mem_of_lookup_eq_some lk)
    (fun u n => (sub _ n).1.symm)
  apply sewPlacement p
  intro e m i eq
  have a := eq.elim (fun l => l.symm ▸ (s.range e m).1 : i = e.1 → i ∈ y.all.map Loc.addr)
    (fun r => r.symm ▸ (s.range e m).2)
  exact ⟨(live i (DisjointCoreCreate.addresses (x:=y) (List.Subset.refl _) a)).2,
    fun _ n => nd.1.1.1.2.2 _ a _ (List.mem_map_of_mem n)⟩

end Hull
end DCH.Unified.Merger.DisjointCoreBack
