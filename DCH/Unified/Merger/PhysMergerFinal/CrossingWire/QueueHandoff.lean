module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.QueueTransport

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCoreBack
open TieBookWrapper (Heap Row Split Mem)
open GuardWindow GuardWindowBridge Schedule
open SymbolicBridgeSearch
open scoped Classical

/-- Rebuild the queue input using the physically wired divider heap.
The saved ticket arena keeps its original proof and register values. -/
def Inventory.refreshQueue {s : WireStore} {d d' c f : Heap} {ps : List Item} {xs : List Event}
    {v : Mem} {old : Heap}
    (a : Inventory s d' c (eventHeap xs ∪ f) ps) (originals : ItemsFor (eventHeap xs ∪ f) d ps xs)
    (q : QueueInput v xs old (d ∪ f))
    (keys : d.keys = (dividers xs).toFinset) (same : d'.keys = d.keys)
    (events : QueueRows (eventHeap xs) xs) (saved : q.saved.Disjoint s.heap)
    (nodes : ∀ e ∈ xs, (∀ i < e.query.A.length, e.query.a i ∈ f) ∧
      (∀ i < e.query.B.length, e.query.b i ∈ f))
    (fences : ∀ e ∈ xs, ∀ z : LocalSearch.Clipped (d ∪ f) e,
      z.z.l ∉ dividers xs ∧ z.z.r ∉ dividers xs)
    (apart : (eventHeap xs).Disjoint f) :
    QueueInput ⟨v.reg,q.saved ∪ s.heap⟩ xs s.heap (d' ∪ f) := by
  let oldPhy := d ∪ f
  let phy := d' ∪ f
  have frame := inventory_searchFrame a originals keys same nodes
  have sub : CertRefine.Seed.Contains phy s.heap := by
    intro i r lk
    by_cases m : i ∈ d'
    · rw [Finmap.lookup_union_left m] at lk
      exact lookup_frame a.split (TieBookWrapper.leftRead lk)
    rw [Finmap.lookup_union_right m] at lk
    exact lookup_frame a.split (TieBookWrapper.rightRead a.disjoint (TieBookWrapper.rightRead apart lk))
  have work (tail : List Event) (m : tail ⊆ xs) (ev : QueueRows (eventHeap xs) tail)
      (st : LocalSearch.Stream old oldPhy q.pool q.entries tail) :
      LocalSearch.Stream s.heap phy q.pool q.entries tail := by
    induction tail with
    | nil => trivial
    | cons e tail ih =>
      obtain ⟨_,next_,valid,⟨cl⟩,fresh,rest⟩ := st
      have me := m List.mem_cons_self
      have diff (i : ℕ) (off : i ∉ oldPhy) : i ∉ phy := by
        intro n
        exact off ((Finmap.mem_union.mp n).elim
          (fun h => Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (same ▸ Finmap.mem_keys.mpr h))))
          (fun h => Finmap.mem_union.mpr (.inr h)))
      exact ⟨lookup_frame a.split (TieBookWrapper.rightRead a.disjoint (TieBookWrapper.leftRead ev.1)),
        next_,valid,Clipped.transport cl me frame (fences e me cl).1 (fences e me cl).2,
        diff _ fresh,ih (fun _ n => m (.tail _ n)) ev.2.2.2 rest⟩
  exact queueInput_transfer q rfl (work xs (List.Subset.refl _) events q.stream) ⟨rfl,saved⟩ sub
    (fun i m => a.split.eq ▸ Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr
      (.inl (Finmap.mem_keys.mp ((same.trans keys).symm ▸ List.mem_toFinset.mpr m))))))

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
