module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Stage3

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row Split)
open GuardWindowBridge.Schedule
open scoped Classical

def restrictRows (g : Heap) (is : List ℕ) : Heap :=
  is.foldr (fun i h => match g.lookup i with | none => h | some r => h.insert i r) ∅

theorem restrictRows_lookup (g : Heap) (is : List ℕ) (i : ℕ) :
    (restrictRows g is).lookup i = if i ∈ is then g.lookup i else none := by
  induction is with
  | nil => simp [restrictRows]
  | cons j js ih =>
    change (match g.lookup j with
      | none => restrictRows g js
      | some r => (restrictRows g js).insert j r).lookup i = _
    by_cases eq : i = j
    · subst j
      cases rd : g.lookup i <;> simp [rd,ih]
    cases g.lookup j <;> simp [eq,ih]

theorem restrictRows_keys (g : Heap) (is : List ℕ) (live : ∀ i ∈ is, i ∈ g) :
    (restrictRows g is).keys = is.toFinset := by
  ext i
  rw [List.mem_toFinset,Finmap.mem_keys,← not_iff_not,← Finmap.lookup_eq_none,restrictRows_lookup]
  by_cases m : i ∈ is
  · simp [m,Finmap.lookup_eq_none,live _ m]
  simp [m]

theorem retained_after_collect {g d c f : Heap} {s : WireStore} {ps : List Item}
    {xs : List Event} {qs rs}
    (a : Inventory s d c (eventHeap xs ∪ f) ps)
    (keys : d.keys = (dividers xs).toFinset) (sep : (eventHeap xs).Disjoint f)
    (done : Drained xs s.heap g qs rs) :
    Split g (restrictRows g (dividers xs)) (c ∪ f) := by
  have ev (i) : i ∈ eventHeap xs ↔ i ∈ xs.map Event.slot := by
    rw [← Finmap.mem_keys,eventHeap_keys,List.mem_toFinset]
  have dv (i) : i ∈ d ↔ i ∈ dividers xs := by
    rw [← Finmap.mem_keys,keys,List.mem_toFinset]
  have save (i) (e : i ∉ xs.map Event.slot) (b : i ∉ dividers xs) :
      g.lookup i = (c ∪ f).lookup i := by
    have m := done.keep i e b
    rw [a.split.eq] at m
    by_cases live : i ∈ c
    · rw [Finmap.lookup_union_left live] at m ⊢
      exact m
    · rw [Finmap.lookup_union_right live,Finmap.lookup_union_right ((dv i).not.mpr b),
        Finmap.lookup_union_right ((ev i).not.mpr e)] at m
      rwa [Finmap.lookup_union_right live]
  have apart : (restrictRows g (dividers xs)).Disjoint (c ∪ f) := by
    intro i m n
    have b : i ∈ dividers xs := by
      by_contra off
      exact (Finmap.lookup_eq_none.mp (by simp [restrictRows_lookup,off])) m
    have md := (dv i).mpr b
    exact (Finmap.mem_union.mp n).elim
      (fun k => a.split.sep _ k (Finmap.mem_union.mpr (.inl md)))
      (fun k => a.disjoint _ md (Finmap.mem_union.mpr (.inr k)))
  refine ⟨?_,apart⟩
  apply Finmap.ext_lookup
  intro i
  by_cases b : i ∈ dividers xs
  · have none : i ∉ c ∪ f := by
      have md := (dv i).mpr b
      exact fun n => (Finmap.mem_union.mp n).elim
        (fun k => a.split.sep _ k (Finmap.mem_union.mpr (.inl md)))
        (fun k => a.disjoint _ md (Finmap.mem_union.mpr (.inr k)))
    rw [Finmap.lookup_union_left_of_not_in none,restrictRows_lookup,ite_eq_left b]
  rw [Finmap.lookup_union_right (Finmap.lookup_eq_none.mp (by simp [restrictRows_lookup,b]))]
  by_cases e : i ∈ xs.map Event.slot
  · have n : i ∉ g := by rw [← Finmap.mem_keys,done.domain]; simp [e]
    have off : i ∉ c ∪ f := fun n => (Finmap.mem_union.mp n).elim
      (fun k => a.split.sep _ k (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl ((ev i).mpr e))))))
      (fun k => sep _ ((ev i).mpr e) k)
    rw [Finmap.lookup_eq_none.mpr n,Finmap.lookup_eq_none.mpr off]
  exact save i e b

theorem hull_after_collect {g d c f : Heap} {s : WireStore} {ps : List Item}
    {xs : List Event} {qs rs} {x : Data} {jobs : List Job}
    (a : Inventory s d c (eventHeap xs ∪ f) ps) (keys : d.keys = (dividers xs).toFinset)
    (sep : (eventHeap xs).Disjoint f) (nd : (dividers xs).Nodup)
    (wire : Wiring x s.heap xs jobs) (done : Drained xs s.heap g qs rs) :
    let boxes := restrictRows g (dividers xs)
    Split g boxes (c ∪ f) ∧ Hull.Boxes (c ∪ f) g jobs ∧ Hull.Boxes f (boxes ∪ f) jobs := by
  intro boxes
  have sp := retained_after_collect a keys sep done
  have live (i : ℕ) (m : i ∈ dividers xs) : i ∈ g := by
    have v : i ∈ (qs.zip rs).map Collect.sep := by
      rw [pairDividers done.hits,done.order]
      exact m
    obtain ⟨p,mp,rfl⟩ := List.mem_map.mp v
    obtain ⟨_,_,rd⟩ := done.records p mp
    exact Finmap.mem_of_lookup_eq_some rd
  have boxKeys := restrictRows_keys _ _ live
  have read (i) (m : i ∈ dividers xs) : boxes.lookup i = g.lookup i := by
    simp [boxes,restrictRows_lookup,m]
  refine ⟨sp,?_,assignments_boxes wire.assignments done boxKeys
    (rows_disjoint_union_right.mp sp.sep).2 read nd⟩
  rw [sp.eq]
  exact assignments_boxes wire.assignments done boxKeys sp.sep read nd

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
