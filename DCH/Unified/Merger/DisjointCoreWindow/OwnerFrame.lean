module
public import DCH.Unified.Merger.DisjointCoreWindow.OwnerCommit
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

open TaggedLane SymbolicApply

variable {h g f k : Heap} {vs : List Loc} {owner : TaggedPoint → Word} {is : List ℕ}

theorem reframe (sp : Split h k f) (ks : g.keys = h.keys) (sub : ∀ i ∈ is, i ∈ k)
    (away : ∀ i ∉ is, g.lookup i = h.lookup i) :
    ∃ w, Split g w f ∧ w.keys = k.keys := by
  induction is generalizing h k with
  | nil =>
    have eq : g = h := Finmap.ext_lookup fun i => away i (by simp)
    exact ⟨k,eq.symm ▸ sp,rfl⟩
  | cons i is ih =>
    have m := sub _ List.mem_cons_self
    have mem : i ∈ h := by rw [sp.eq];exact Finmap.mem_union.mpr (.inl m)
    obtain ⟨row,lk⟩ := Finmap.mem_iff.mp (show i ∈ g by rwa [← Finmap.mem_keys,ks,Finmap.mem_keys])
    have hkeys : (h.insert i row).keys = h.keys := by
      rw [keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr mem)]
    have kkeys : (k.insert i row).keys = k.keys := by
      rw [keys_insert_eq,Finset.insert_eq_of_mem (Finmap.mem_keys.mpr m)]
    rw [← kkeys]
    apply ih (sp.insert (sp.sep _ m) _) (ks.trans hkeys.symm)
    · intro j n;exact Finmap.mem_insert.mpr (.inr (sub _ (.tail _ n)))
    intro j off
    by_cases e : j = i
    · subst j;rw [lk,Finmap.lookup_insert]
    rw [Finmap.lookup_insert_of_ne _ e,away _ (by simp [e,off])]

theorem Committed.frame (done_ : Committed h g owner vs) (sp : Split h k f)
    (live : ∀ v ∈ vs, v.addr ∈ k) :
    ∃ w, Split g w f ∧ w.keys = k.keys ∧ Committed k w owner vs := by
  have sub (i) (m : i ∈ vs.map Loc.addr) : i ∈ k := by
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    exact live _ mv
  obtain ⟨w,part,keys⟩ := reframe sp done_.keys sub done_.away
  have eq (i) (same : g.lookup i = h.lookup i) : w.lookup i = k.lookup i := by
    by_cases m : i ∈ k
    · obtain ⟨r,lk⟩ := Finmap.mem_iff.mp m
      exact (unframe part (same.trans (sp.read lk)) (sp.sep _ m)).trans lk.symm
    have n : i ∉ w := by rwa [← Finmap.mem_keys,keys,Finmap.mem_keys]
    rw [Finmap.lookup_eq_none.mpr n,Finmap.lookup_eq_none.mpr m]
  refine ⟨w,part,keys,keys,fun v m => eq _ (done_.nodes v m),?_,fun i m => eq _ (done_.away i m)⟩
  intro v mv
  obtain ⟨row,rd,lk⟩ := done_.locs v mv
  have off := sp.sep _ (live _ mv)
  exact ⟨row,unframe sp rd off,unframe part lk off⟩

theorem pair_unique (nodes : (vs.map Loc.node).Nodup) (locs : (vs.map Loc.addr).Nodup)
    (sep : ∀ v ∈ vs, ∀ w ∈ vs, v.node ≠ w.addr) : (vs.flatMap pair).Nodup := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons,List.nodup_cons] at nodes locs
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨by simpa [pair] using sep v List.mem_cons_self v List.mem_cons_self,
      ih nodes.2 locs.2 (fun _ m _ n => sep _ (.tail _ m) _ (.tail _ n)),?_⟩
    intro i mi j mj
    obtain ⟨w,mw,hit⟩ := List.mem_flatMap.mp mj
    simp [pair] at mi hit
    rcases mi with rfl|rfl <;> rcases hit with rfl|rfl
    · exact fun e => nodes.1 (List.mem_map.mpr ⟨w,mw,e.symm⟩)
    · exact sep _ List.mem_cons_self _ (.tail _ mw)
    · exact (sep _ (.tail _ mw) _ List.mem_cons_self).symm
    exact fun e => locs.1 (List.mem_map.mpr ⟨w,mw,e.symm⟩)

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
