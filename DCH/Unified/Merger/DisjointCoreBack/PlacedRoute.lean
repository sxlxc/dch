module
public import DCH.Unified.Merger.DisjointCoreBack.PlacedHull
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

def Low (h g : Heap) := ∀ i r, h.lookup i = some r → ∃ q, g.lookup i = some q ∧
  ∀ k : Fin 10, k.val < 6 → q k = r k

theorem placedLow (s : Skeleton y z v ps h) (p : Placement h g y.all.toFinset tab) : Low h g := by
  intro i r lk
  by_cases loc : ∃ u ∈ y.all, i = u.addr
  · obtain ⟨u,n,rfl⟩ := loc
    refine ⟨_,p.loc u (List.mem_toFinset.mpr n) _ lk,fun k m => ?_⟩
    exact Function.update_of_ne (show k ≠ 6 by omega) ..
  by_cases ca : ∃ u ∈ y.all, i = u.cache
  · obtain ⟨u,n,rfl⟩ := ca
    obtain ⟨b,q⟩ : ∃ b, u ∈ y.lane b :=
      (List.mem_append.mp n).elim (fun l => ⟨false,l⟩) (fun r => ⟨true,r⟩)
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp q
    obtain rfl := Option.some.inj (lk.symm.trans (s.cells b j hj).2.2.1)
    refine ⟨_,p.cache _ (List.mem_toFinset.mpr n),fun k m => ?_⟩
    exact Function.update_of_ne (show k ≠ 7 by omega) ..
  exact ⟨_,(p.keep _ (Finmap.mem_of_lookup_eq_some lk) (fun w n =>
    ⟨fun e => loc ⟨w,List.mem_toFinset.mp n,e⟩,fun e => ca ⟨w,List.mem_toFinset.mp n,e⟩⟩)).trans lk,
    fun _ _ => rfl⟩

theorem Low.live (p : Low h g) (m : i ∈ h.keys) : i ∈ g.keys := by
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp m)
  obtain ⟨_,rd,_⟩ := p _ _ lk
  exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)

theorem Low.field (p : Low h g) {k : Fin 10} {w : Word} (n : k.val < 6)
    (a : Field h i k w) : Field g i k w := by
  obtain ⟨_,lk,e⟩ := a
  obtain ⟨_,rd,eq⟩ := p _ _ lk
  exact ⟨_,rd,(eq _ n).trans e⟩

theorem Low.path (p : Low h g) (a : Path x h i j es) : Path x g i j es := by
  induction a with
  | stop m => exact .stop ⟨p.live m.1,m.2⟩
  | next off ne step _ ih => exact .next off ne (p.field (k:=1) (by decide) step) ih

theorem Low.route (p : Low h g) (a : Route x h i zs j es) : Route x g i zs j es := by
  obtain ⟨k,ls,rs,th,tail,rfl⟩ := a
  refine ⟨k,ls,rs,?_,p.path tail,rfl⟩
  clear tail
  induction th with
  | nil m => exact .nil ⟨p.live m.1,m.2⟩
  | cons a l r _ ih => exact .cons (p.path a) l r ih

theorem Low.ready (p : Low h g) (a : Ready z v ps h) : Ready z v ps g := by
  refine ⟨⟨a.line.nd,fun i m => p.live (a.line.live i m)⟩,p.live a.root,a.off,?_⟩
  intro q n
  exact ⟨p.field (by decide) (a.payload q n).1,p.field (by decide) (a.payload q n).2⟩

theorem tracks (s : Skeleton y z v ps h) (p : Placement h g y.all.toFinset tab)
    (b : Bool) (m : i ∈ nodes y b) : h.lookup i = g.lookup i := by
  obtain ⟨w,n,rfl⟩ := List.mem_map.mp m
  have mem := List.mem_toFinset.mpr (DisjointCoreCreate.refs (inAll n)).2.2
  rw [← s.inv.keys,Finmap.keys_erase,Finset.mem_erase] at mem
  have nd := s.inv.simple
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
  have off := nd.1.1.2.2
  refine (p.keep _ (Finmap.mem_keys.mp mem.2) ?_).symm
  intro u q
  have k := List.mem_toFinset.mp q
  have r := List.mem_map_of_mem (f:=Loc.node) (inAll n)
  exact ⟨(off _ (List.mem_append_left _ (List.mem_map_of_mem k)) _ r).symm,
    (off _ (List.mem_append_right _ (List.mem_map_of_mem k)) _ r).symm⟩

end Hull
end DCH.Unified.Merger.DisjointCoreBack
