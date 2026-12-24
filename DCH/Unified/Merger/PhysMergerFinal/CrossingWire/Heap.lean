module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingWire.Link

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CrossingWire
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore
open TieBookWrapper (Heap Row Split)
open scoped Classical

theorem insertRows_split {h g f : Heap} {rs : List (ℕ × Row)}
    (sp : Split h g f) (fresh : ∀ i ∈ rs.map Prod.fst, i ∉ f) :
    Split (insertRows h rs) (insertRows g rs) f := by
  induction rs generalizing h g with
  | nil => exact sp
  | cons r rs ih =>
    exact ih (sp.insert (fresh _ List.mem_cons_self) r.2) (fun _ m => fresh _ (.tail _ m))

theorem insertRows_keys (h : Heap) (rs : List (ℕ × Row)) :
    (insertRows h rs).keys = h.keys ∪ (rs.map Prod.fst).toFinset := by
  induction rs generalizing h with
  | nil => simp [insertRows]
  | cons r rs ih =>
    change (insertRows (h.insert r.1 r.2) rs).keys = _
    rw [ih,keys_insert_eq]
    simp [Finset.insert_union,Finset.union_insert]

theorem insertRows_read {h : Heap} {rs : List (ℕ × Row)} {i : ℕ} {r : Row}
    (nd : (rs.map Prod.fst).Nodup) (m : (i,r) ∈ rs) :
    (insertRows h rs).lookup i = some r := by
  induction rs generalizing h with
  | nil => simp at m
  | cons u rs ih =>
    have n := List.nodup_cons.mp nd
    rcases List.mem_cons.mp m with rfl|m
    · exact (lookup_insertRows n.1).trans (Finmap.lookup_insert _)
    exact ih n.2 m

theorem allocation_fresh {h : Heap} {q : Edges} {b a : Word} :
    ∀ j ∈ (q.rows (h.keys.sup Nat.succ) b a).map Prod.fst, j ∉ h := by
  intro j m live
  have lt := Finset.le_sup (f := Nat.succ) (Finmap.mem_keys.mpr live)
  change j+1 ≤ h.keys.sup Nat.succ at lt
  simp only [Edges.rows,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
  omega

theorem lookup_frame {h g f : Heap} (sp : Split h g f) {i : ℕ} {r : Row}
    (lk : f.lookup i = some r) : h.lookup i = some r := by
  rw [sp.eq]
  exact TieBookWrapper.rightRead sp.sep lk

theorem putDividers {h c d f : Heap} (sp : Split h c (d ∪ f)) (df : d.Disjoint f)
    (last : Option ℕ) {box site : ℕ} (live : box ∈ d) (old : ∀ i ∈ last, i ∈ d) :
    Split (updField (updField h (some box) 5 (.ptr site)) last 6 (.ptr box)) c
      (updField (updField d (some box) 5 (.ptr site)) last 6 (.ptr box) ∪ f) := by
  have update (g : Heap) (p : Split g c (d ∪ f)) {o : Option ℕ} {j : Fin 10} {w : Word}
      (own : ∀ i, o = some i → i ∈ d) :
      Split (updField g o j w) c (updField d o j w ∪ f) := by
    have rev : Split g (d ∪ f) c := ⟨p.eq.trans (rows_union_comm p.sep),rows_disjoint_comm p.sep⟩
    have out := rev.poke (fun i eq => Finmap.mem_union.mpr (.inl (own i eq))) j w
    rw [updField_union_left _ _ df own] at out
    exact ⟨out.eq.trans (rows_union_comm out.sep),rows_disjoint_comm out.sep⟩
  have one := update h sp (o:=some box) (j:=5) (w:=.ptr site)
    (fun i eq => (Option.some.inj eq) ▸ live)
  let d' := updField d (some box) 5 (.ptr site)
  have dq : d'.Disjoint f := TieBookWrapper.sepKeys (updField_keys ..) df
  have rev : Split (updField h (some box) 5 (.ptr site)) (d' ∪ f) c :=
    ⟨one.eq.trans (rows_union_comm one.sep),rows_disjoint_comm one.sep⟩
  have owned (i) (eq : last = some i) : i ∈ d' := by
    rw [← Finmap.mem_keys,updField_keys,Finmap.mem_keys]
    rw [eq] at old
    exact old _ rfl
  have out := rev.poke (fun i eq => Finmap.mem_union.mpr (.inl (owned i eq))) 6 (.ptr box)
  rw [updField_union_left _ _ dq owned] at out
  exact ⟨out.eq.trans (rows_union_comm out.sep),rows_disjoint_comm out.sep⟩

end DCH.Unified.Merger.PhysMergerFinal.CrossingWire
