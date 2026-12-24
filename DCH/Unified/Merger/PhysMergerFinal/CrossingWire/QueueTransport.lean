module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Queue

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCoreBack
open TieBookWrapper (Heap Row Split Mem)
open GuardWindow GuardWindowBridge Schedule
open SymbolicBridgeSearch
open scoped Classical

/-- Replace the certified search arena by one with the same search-node
rows and the same first five fields in every separator row. -/
structure SearchFrame (h g : Heap) (xs : List Event) : Prop where
  rows : PreservesFields h g
  stable : ∀ i ∉ dividers xs, g.lookup i = h.lookup i
  nodes : ∀ e ∈ xs, (∀ i < e.query.A.length, e.query.a i ∉ dividers xs) ∧
    (∀ i < e.query.B.length, e.query.b i ∉ dividers xs)

theorem Clipped.transport {h g : Heap} {xs : List Event} {e : Event}
    (a : LocalSearch.Clipped h e) (m : e ∈ xs) (frame : SearchFrame h g xs)
    (offL : a.z.l ∉ dividers xs) (offR : a.z.r ∉ dividers xs) :
    Nonempty (LocalSearch.Clipped g e) := by
  have live : a.z.live g :=
    ⟨(frame.stable _ offL).trans a.live.1,(frame.stable _ offR).trans a.live.2⟩
  have stable (i) (off : i ∉ dividers xs) : (a.z.cut g).lookup i = (a.z.cut h).lookup i := by
    by_cases r : i = a.z.r
    · rw [r,LocalSearch.Fence.cut,Finmap.lookup_insert,LocalSearch.Fence.cut,Finmap.lookup_insert]
    by_cases l : i = a.z.l
    · rw [LocalSearch.Fence.cut,Finmap.lookup_insert_of_ne _ r,l,Finmap.lookup_insert,
        LocalSearch.Fence.cut,Finmap.lookup_insert_of_ne _ (l ▸ r),Finmap.lookup_insert]
    rw [a.z.free l r,a.z.free l r,frame.stable _ off]
  have fields : PreservesFields (a.z.cut h) (a.z.cut g) := by
    intro i r lk
    by_cases off : i ∉ dividers xs
    · exact ⟨r,(stable i off).trans lk,fun _ _ _ => rfl⟩
    have l : i ≠ a.z.l := fun eq => off (eq ▸ offL)
    have r' : i ≠ a.z.r := fun eq => off (eq ▸ offR)
    rw [a.z.free l r'] at lk ⊢
    exact frame.rows _ _ lk
  refine ⟨⟨a.z,live,a.left,a.right,a.chains.ta,a.chains.tb,
    ⟨a.chains.left.toLayout,fun i hi => (stable _ ((frame.nodes e m).1 i hi)).trans
      (a.chains.left.nodeRow i hi)⟩,
    ⟨a.chains.right.toLayout,fun i hi => (stable _ ((frame.nodes e m).2 i hi)).trans
      (a.chains.right.nodeRow i hi)⟩,?_⟩⟩
  exact fields.separator (fun _ _ p => fields.point p) a.chains.divider

theorem inventory_searchFrame {s : WireStore} {d d' c f : Heap}
    {ps : List Item} {xs : List Event}
    (a : Inventory s d' c (eventHeap xs ∪ f) ps)
    (originals : ItemsFor (eventHeap xs ∪ f) d ps xs)
    (keys : d.keys = (dividers xs).toFinset) (same : d'.keys = d.keys)
    (nodes : ∀ e ∈ xs, (∀ i < e.query.A.length, e.query.a i ∈ f) ∧
      (∀ i < e.query.B.length, e.query.b i ∈ f)) : SearchFrame (d ∪ f) (d' ∪ f) xs := by
  have out {i} (off : i ∉ dividers xs) : i ∉ d := by
    rwa [← Finmap.mem_keys,keys,List.mem_toFinset]
  have out' {i} (off : i ∉ dividers xs) : i ∉ d' := by
    rwa [← Finmap.mem_keys,same,keys,List.mem_toFinset]
  have stable (i) (off : i ∉ dividers xs) : (d' ∪ f).lookup i = (d ∪ f).lookup i := by
    rw [Finmap.lookup_union_right (out off),Finmap.lookup_union_right (out' off)]
  refine ⟨?_,stable,fun e m => ⟨fun i hi off => ?_,fun i hi off => ?_⟩⟩
  · intro i r lk
    by_cases m : i ∈ dividers xs
    · have live : i ∈ d := Finmap.mem_keys.mp (keys.symm ▸ List.mem_toFinset.mpr m)
      rw [Finmap.lookup_union_left live] at lk
      obtain ⟨u,rd,eq⟩ := a.dividerPreservation originals keys _ _ lk
      exact ⟨u,TieBookWrapper.leftRead rd,eq⟩
    exact ⟨r,(stable i m).trans lk,fun _ _ _ => rfl⟩
  · exact a.disjoint _ (Finmap.mem_keys.mp ((same.trans keys).symm ▸ List.mem_toFinset.mpr off))
      (Finmap.mem_union.mpr (.inr ((nodes e m).1 i hi)))
  exact a.disjoint _ (Finmap.mem_keys.mp ((same.trans keys).symm ▸ List.mem_toFinset.mpr off))
    (Finmap.mem_union.mpr (.inr ((nodes e m).2 i hi)))

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
