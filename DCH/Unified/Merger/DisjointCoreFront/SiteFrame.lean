module
public import DCH.Unified.Merger.DisjointCore.UnlinkCut
public import DCH.Unified.Merger.DisjointCoreFront.Domains
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DisjointCore
open TieBookWrapper (Heap Split)
open scoped Classical

variable {x : Data} {b : Bool} {r : ℕ} {h f g : Heap} {z : SiteData}

private theorem complement (h : Heap) (xs : List ℕ) :
    ∃ f : Heap, ∀ i, f.lookup i = if i ∈ xs then none else h.lookup i := by
  induction xs with
  | nil => exact ⟨h,by simp⟩
  | cons i xs ih =>
    obtain ⟨k,p⟩ := ih
    refine ⟨k.erase i,fun j => ?_⟩
    by_cases e : j = i
    · subst j;simp
    rw [Finmap.lookup_erase_ne e,p]
    simp [e]

theorem separate {a : Heap} (sub : ∀ i row, a.lookup i = some row → h.lookup i = some row) :
    ∃ f, Split h a f ∧ ∀ i, i ∉ a.keys → f.lookup i = h.lookup i := by
  obtain ⟨k,lk⟩ := complement h a.keys.toList
  have keep (i) (m : i ∉ a.keys) : k.lookup i = h.lookup i := by simp [lk,m]
  refine ⟨k,⟨?_,?_⟩,keep⟩
  · apply Finmap.ext_lookup
    intro i
    by_cases n : i ∈ a
    · obtain ⟨v,e⟩ := Finmap.mem_iff.mp n
      rw [Finmap.lookup_union_left n,e,sub i v e]
    rw [Finmap.lookup_union_right n,keep i (by rwa [Finmap.mem_keys])]
  intro i n
  apply Finmap.lookup_eq_none.mp
  simp [lk,Finmap.mem_keys.mpr n]

theorem site_simple (graph : Graph x r h) (m : z ∈ x.both) : z.ids.Nodup :=
  (List.nodup_flatMap.mp (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).2.1).1 z m

theorem cache_outside (graph : Graph x r h) (m : z ∈ x.both) {v : Loc} (n : v ∈ x.all) :
    v.cache ∉ z.storage.keys := by
  intro hit
  have sep := (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).2.2
  exact sep _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem n)))) _ (List.mem_flatMap.mpr ⟨z,m,
      List.mem_append_right _ (Finset.mem_toList.mpr hit)⟩) rfl

theorem line_outside (graph : Graph x r h) (m : z ∈ x.both) {l : Line}
    (n : l ∈ z.lo.line ∨ l ∈ z.hi.line) : l.addr ∉ z.storage.keys := by
  have dis := (List.nodup_append.mp (site_simple graph m)).2.2
  intro hit
  apply dis _ _ _ (Finset.mem_toList.mpr hit) rfl
  rcases n with n|n
  · simp [show z.lo.line = some l from n]
  simp [show z.hi.line = some l from n]

theorem cache_read (graph : Graph x r h) {v : Loc} (n : v ∈ x.all) :
    h.lookup v.cache = some (cacheRow v) := by
  have pos : ∃ a, v ∈ x.lane a := by
    rcases List.mem_append.mp n with m|m
    · exact ⟨false,m⟩
    exact ⟨true,m⟩
  obtain ⟨a,k⟩ := pos
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp k
  exact ((graph.lanes a).cells i hi).2.2.1

theorem loc_outside (graph : Graph x r h) (m : z ∈ x.both) {v : Loc} (n : v ∈ x.all) :
    v.addr ∉ z.storage.keys := by
  intro hit
  have sep := (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).2.2
  exact sep _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem n)))) _ (List.mem_flatMap.mpr ⟨z,m,
      List.mem_append_right _ (Finset.mem_toList.mpr hit)⟩) rfl

theorem separate_site {k tab} (a : LiveGraph x r h k tab) (m : z ∈ x.archive b) (part : Split g k f) :
    ∃ rest, Split g z.storage rest ∧
      (∀ v ∈ x.all, rest.lookup v.cache = some (cached v)) ∧
      (∀ v ∈ x.all, ∀ row, h.lookup v.addr = some row → rest.lookup v.addr = some (pinned row (tab v))) ∧
      ∀ l, l ∈ z.lo.line ∨ l ∈ z.hi.line →
        l.a ∈ x.all ∧ l.b ∈ x.all ∧ rest.lookup l.addr = some (lineRow l) ∧
        (∀ v ∈ l.hitA, SymbolicCreate.TaggedPointRow rest v.cache v.point) ∧ (∀ v ∈ l.hitB, SymbolicCreate.TaggedPointRow rest v.cache v.point) := by
  have graph := a.graph
  have site {i} {r : TieBookWrapper.Row} (k : i ∈ z.ids) (l : h.lookup i = some r) :=
    part.read (Placement.internal graph a.placed (.inr (List.mem_flatMap.mpr ⟨z,both_mem m,k⟩)) l)
  obtain ⟨_,_,_,sub,_⟩ := (graph.resident b).trees z m
  obtain ⟨k,sp,keep⟩ := separate (a:=z.storage) (h:=g) (fun i v lk =>
    site (List.mem_append_right _ (Finset.mem_toList.mpr
      (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)))) (sub i v lk))
  refine ⟨k,sp,fun v n => (keep _ (cache_outside graph (both_mem m) n)).trans
    (part.read (a.placed.cache v (List.mem_toFinset.mpr n))),fun v n _ lk =>
      (keep _ (loc_outside graph (both_mem m) n)).trans (part.read (a.placed.loc v (List.mem_toFinset.mpr n) _ lk)),?_⟩
  have tag (v : Loc) (n : x.hitPoint v) : SymbolicCreate.TaggedPointRow k v.cache v.point := by
    rcases n with n|⟨c,mc,e⟩
    · exact ⟨_,(keep _ (cache_outside graph (both_mem m) n)).trans
        (part.read (a.placed.cache v (List.mem_toFinset.mpr n))),rfl,rfl,rfl⟩
    have loc : v.cache ∈ (x.cuts false ++ x.cuts true).flatMap Cut.ids :=
      List.mem_flatMap.mpr ⟨_,mc,by rcases e with rfl|rfl <;> simp [Cut.ids]⟩
    have off : v.cache ∉ z.storage.keys := by
      intro hit
      have sep := (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).2.2
      exact sep _ (List.mem_append_right _ loc) _ (List.mem_flatMap.mpr ⟨z,both_mem m,
        List.mem_append_right _ (Finset.mem_toList.mpr hit)⟩) rfl
    apply Cut.tagged
    rw [keep _ off]
    apply part.read
    apply a.cut_keep loc
    obtain ⟨d,n⟩ : ∃ d, c ∈ x.cuts d :=
      (List.mem_append.mp mc).elim (fun u => ⟨false,u⟩) (fun u => ⟨true,u⟩)
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp n
    exact e.elim (fun eq => eq.symm ▸ ((graph.lanes d).cut _ hi).1)
      (fun eq => eq.symm ▸ ((graph.lanes d).cut _ hi).2.1)
  intro l n
  rw [keep _ (line_outside graph (both_mem m) n)]
  have member : l.addr ∈ z.ids := by
    rcases n with k|k
    · simp [SiteData.ids,show z.lo.line = some l from k]
    simp [SiteData.ids,show z.hi.line = some l from k]
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨_,lo,up,_⟩ := (graph.resident b).rows i hi
  obtain ⟨a,c,lk,more⟩ := n.elim (lo.2.2 l) (up.2.2 l)
  exact ⟨a,c,site member lk,fun _ e => tag _ (more.1.point _ e),fun _ e => tag _ (more.2 _ e)⟩

end DCH.Unified.Merger.DisjointCoreFront
