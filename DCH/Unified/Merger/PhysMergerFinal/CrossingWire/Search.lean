module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Result

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open TieBookWrapper (Heap Row Split)
open GuardWindow GuardWindowBridge Schedule
open SymbolicBridgeSearch
open scoped Classical

def PreservesFields (h g : Heap) :=
  ∀ i r, h.lookup i = some r → ∃ u, g.lookup i = some u ∧
    ∀ j : Fin 10, j ≠ 5 → j ≠ 6 → u j = r j

theorem PreservesFields.separator {h g : Heap} {i : ℕ} {z : SymSep}
    (a : PreservesFields h g)
    (copies : ∀ i p, TaggedPointRow h i p → TaggedPointRow g i p)
    (sep : SymSepRow h i z) : SymSepRow g i z := by
  cases z with
  | point p n =>
    obtain ⟨r,lk,k,w,pt⟩ := sep
    obtain ⟨u,rd,eq⟩ := a _ _ lk
    exact ⟨u,rd,(eq 0 (by decide) (by decide)).trans k,
      (eq 1 (by decide) (by decide)).trans w,copies _ _ pt⟩
  | meet p q r s a' b c d =>
    obtain ⟨v,lk,k,h1,h2,h3,h4,t1,t2,t3,t4⟩ := sep
    obtain ⟨u,rd,eq⟩ := a _ _ lk
    exact ⟨u,rd,(eq 0 (by decide) (by decide)).trans k,
      (eq 1 (by decide) (by decide)).trans h1,(eq 2 (by decide) (by decide)).trans h2,
      (eq 3 (by decide) (by decide)).trans h3,(eq 4 (by decide) (by decide)).trans h4,
      copies _ _ t1,copies _ _ t2,copies _ _ t3,copies _ _ t4⟩

theorem PreservesFields.point {h g : Heap} (a : PreservesFields h g)
    {i : ℕ} {p : PerturbCmp.TaggedPoint} (t : TaggedPointRow h i p) : TaggedPointRow g i p := by
  obtain ⟨r,lk,x,y,z⟩ := t
  obtain ⟨u,rd,eq⟩ := a _ _ lk
  exact ⟨u,rd,(eq 0 (by decide) (by decide)).trans x,
    (eq 1 (by decide) (by decide)).trans y,(eq 2 (by decide) (by decide)).trans z⟩

theorem Inventory.dividerPreservation {s : WireStore} {d d' c f : Heap} {ps : List Item}
    {es : List Event}
    (a : Inventory s d' c f ps) (input : ItemsFor f d ps es)
    (keys : d.keys = (dividers es).toFinset) : PreservesFields d d' := by
  intro i r lk
  have m : i ∈ dividers es := by
    have live := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
    exact List.mem_toFinset.mp (keys ▸ live)
  obtain ⟨e,me,ei⟩ := List.mem_map.mp m
  rw [← input.1] at me
  obtain ⟨p,mp,ep⟩ := List.mem_map.mp me
  have addr : p.event.query.sep = i := (congrArg (fun e : Event => e.query.sep) ep).trans ei
  obtain ⟨w,wire⟩ := a.divider p mp
  rw [addr] at wire
  have rd := (input.2 p mp).2
  rw [addr] at rd
  obtain rfl := Option.some.inj (lk.symm.trans rd)
  exact ⟨_,wire,fun j a b => wiredRow_keep _ _ _ j ⟨a,b⟩⟩

theorem Inventory.separator {s : WireStore} {d d' c f : Heap} {ps : List Item}
    {es : List Event} (a : Inventory s d' c f ps) (original : ItemsFor f d ps es)
    {e : Event} (m : e ∈ es)
    (symbolic : ∀ p ∈ ps, p.event.query.z =
      .meet p.edges.a.point p.edges.b.point p.edges.c.point p.edges.d.point
        p.edges.a.cache p.edges.b.cache p.edges.c.cache p.edges.d.cache)
    (points : ∀ p ∈ ps, TaggedPointRow f p.edges.a.cache p.edges.a.point ∧
      TaggedPointRow f p.edges.b.cache p.edges.b.point ∧
      TaggedPointRow f p.edges.c.cache p.edges.c.point ∧
      TaggedPointRow f p.edges.d.cache p.edges.d.point) :
    SymSepRow s.heap e.query.sep e.query.z := by
  rw [← original.1] at m
  obtain ⟨p,mp,rfl⟩ := List.mem_map.mp m
  obtain ⟨w,lk⟩ := a.divider p mp
  have read {i r} (rd : f.lookup i = some r) :=
    lookup_frame a.split (TieBookWrapper.rightRead a.disjoint rd)
  have point {i v} (t : TaggedPointRow f i v) : TaggedPointRow s.heap i v := by
    obtain ⟨r,rd,x,y,z⟩ := t
    exact ⟨_,read rd,x,y,z⟩
  obtain ⟨pa,pb,pc,pd⟩ := points p mp
  rw [symbolic p mp]
  exact ⟨_,lookup_frame a.split (TieBookWrapper.leftRead lk),rfl,rfl,rfl,rfl,rfl,
    point pa,point pb,point pc,point pd⟩

theorem Inventory.oldRows {s : WireStore} {d d' c f : Heap} {ps : List Item} {es : List Event}
    (a : Inventory s d' c f ps) (input : ItemsFor f d ps es)
    (keys : d.keys = (dividers es).toFinset) : PreservesFields (d ∪ f) s.heap := by
  intro i r lk
  by_cases m : i ∈ d
  · rw [Finmap.lookup_union_left m] at lk
    obtain ⟨u,rd,eq⟩ := a.dividerPreservation input keys _ _ lk
    exact ⟨u,lookup_frame a.split (TieBookWrapper.leftRead rd),eq⟩
  rw [Finmap.lookup_union_right m] at lk
  exact ⟨r,lookup_frame a.split (TieBookWrapper.rightRead a.disjoint lk),fun _ _ _ => rfl⟩

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
