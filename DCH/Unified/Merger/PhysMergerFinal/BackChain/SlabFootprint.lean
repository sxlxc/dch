module
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.SlabFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack.Slab
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCoreCreate MergerBands SymbolicCreate
open TieBookWrapper (Heap Split)
open scoped Classical

theorem Ready.footprint {p : Plan} {h f : Heap} (ready : Ready p h f) :
    ∃ b a, Footprint p h b a f := by
  obtain ⟨b,g,cs,ret,old,inv,links,defs,ren⟩ := ready.retire
  obtain ⟨a,hp,dis,_,_⟩ := ren.scratch
  change p.slice g = a ∪ f at hp
  have keys : g.keys = a.keys ∪ f.keys := by
    have e := congrArg Finmap.keys hp
    simpa only [Plan.slice, updField_keys, Finmap.keys_union] using e
  have asub : HeapSub a g := by
    intro i row lk
    have m := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
    have off : p.stop ≠ some i := by
      intro e
      exact dis _ (Finmap.mem_keys.mp m) (Finmap.mem_keys.mp (ready.last i e))
    have e : (p.slice g).lookup i = some row := by
      rw [hp, Finmap.lookup_union_left (Finmap.mem_keys.mp m)]
      exact lk
    exact (updField_lookup_ne 1 .nil off).symm.trans e
  let rest := Arena.clearedRows g a.keys.toList
  have sp : Split g a rest := PhysMergerFinal.BackChain.split_of_sub asub
  have hrest : Arena.clearedRows h (b.keys ∪ a.keys).toList = rest := by
    apply Finmap.ext_lookup
    intro i
    simp only [rest,Arena.clearedRows_lookup,Finset.mem_toList,Finset.mem_union]
    by_cases m : i ∈ a.keys
    · by_cases n : i ∈ b.keys <;> simp [m,n]
    · by_cases n : i ∈ b.keys
      · have off : i ∉ g := fun hit => ret.sep _ (Finmap.mem_keys.mp n) hit
        simp [m,n,Finmap.lookup_eq_none.mpr off]
      · have off : i ∉ b := fun hit => n (Finmap.mem_keys.mpr hit)
        simp [m,n,ret.eq,Finmap.lookup_union_right off]
  have stop : ∀ i, p.stop = some i → i ∈ rest := by
    intro i e
    have mf := ready.last i e
    have ma : i ∉ a.keys := fun m => dis _ (Finmap.mem_keys.mp m) (Finmap.mem_keys.mp mf)
    rw [← Finmap.mem_keys, Arena.clearedRows_keys, Finset.mem_sdiff, Finset.toList_toFinset, keys]
    exact ⟨Finset.mem_union_right _ mf,ma⟩
  have slice : p.slice g = a ∪ p.slice rest := by
    unfold Plan.slice
    rw [sp.eq, rows_union_comm sp.sep, updField_union_left _ _ (rows_disjoint_comm sp.sep) stop]
    exact rows_union_comm (TieBookWrapper.sepKeys (updField_keys ..) (rows_disjoint_comm sp.sep))
  have sub : HeapSub f (p.slice rest) := by
    intro i row lk
    have off : i ∉ a := fun m => dis _ m (Finmap.mem_of_lookup_eq_some lk)
    have same := congrArg (Finmap.lookup i) (slice.symm.trans hp)
    rw [Finmap.lookup_union_right off,Finmap.lookup_union_right off] at same
    exact same.trans lk
  refine ⟨b,a,⟨⟨rest,sp.eq ▸ ret,sp.sep⟩,hrest.symm ▸ sub,dis,⟨cs,old,inv,links,defs⟩,
    hp ▸ ren,ready.src,ready.root,ready.pre,ready.post,ready.last,ready.pool,ready.marks⟩⟩

#print axioms Ready.footprint

end DCH.Unified.Merger.DisjointCoreBack.Slab
