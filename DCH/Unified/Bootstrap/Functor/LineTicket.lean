module

public import DCH.Unified.Bootstrap.Functor.FreshBounds
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

open IntervalTree Sentinels.Symbolic PolyPage PolyPageOps PolyFleet
open RecordKeys.VerticalPathMachine (nodeId)


variable {p : Point} {ts ts' owned : Rows 12} {dir : TicketState} {b : TicketBook}
  {rt count power hd : Word}

theorem intern_hit (h : p ∈ b.domain) : (b.intern p).ret = b := by
  obtain ⟨i, read⟩ := h
  simp only [TicketBook.intern, (LineMap.lookup_ok b.index p).1, read]

theorem intern_miss (h : p ∉ b.domain) :
    (b.intern p).ret.tag p = b.next ∧ (b.intern p).ret.next = b.next + 1 := by
  cases r : b.index.find? (toLex p) with
  | some i => exact (h ⟨i, r⟩).elim
  | none =>
    simp only [TicketBook.intern, (LineMap.lookup_ok b.index p).1, r]
    exact ⟨by simp [TicketBook.tag, TicketBook.push, LineMap.read_write], rfl⟩

theorem fresh_line_args (ok : Valid J cp u x amount) (miss : p ∉ u.book.domain)
    (book : TicketRep12 ts (u.book.intern p).ret rt count power hd dir) :
    let b := (u.book.intern p).ret
    let i := u.book.next
    (∀ k ∈ Finset.range i, b.decode k ≠ b.decode i) ∧
      PointAt12 ts (dir.tkAddr i) (RecordKeys.Row.ofPoint b.tag (b.decode i)) := by
  obtain ⟨ext, known, _⟩ := u.book.intern_ok p
  have same := ((u.book.intern p).ret.named known).2
  have tag := (intern_miss miss).1
  rw [tag] at same
  dsimp only
  rw [same]
  refine ⟨?_, tag ▸ book.pointAt12 known⟩
  intro k hk
  rw [ext.decode _ (Finset.mem_range.mp hk)]
  exact fun eq => miss (eq ▸ (ok.old_line hk).1)

theorem line_link {i : ℕ} {w : Fin 12 → Word} {v : Word}
    (book : TicketRep12 ts b rt count power hd dir) (read : ts.lookup i = some w)
    (link : ts' = ts.insert i (Function.update w 6 v)) :
    TicketRep12 ts' b rt count power hd dir ∧ ts'.keys = ts.keys ∧ Barrier.projectN 6 ts' = Barrier.projectN 6 ts ∧ MarkExtension ts ts' := by
  subst ts'
  have keys : (ts.insert i (Function.update w 6 v)).keys = ts.keys := by
    rw [PolyNavAlloc.rows_keys_insert, Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some read)]
  have proj : Barrier.projectN 6 (ts.insert i (Function.update w 6 v)) = Barrier.projectN 6 ts := by
    apply Finmap.ext_lookup
    intro a
    rw [Barrier.projectN_lookup, Barrier.projectN_lookup]
    by_cases e : a = i
    · subst a
      rw [Finmap.lookup_insert, read]
      apply congrArg some
      ext k
      exact Function.update_of_ne (by simp [Fin.ext_iff]; omega) _ _
    · rw [Finmap.lookup_insert_of_ne _ e]
  refine ⟨book.updateExtra keys proj, keys, proj, keys.symm.subset, ?_, ?_⟩
  · intro a r r' rd rd'
    by_cases e : a = i
    · subst a
      rw [Finmap.lookup_insert] at rd'
      rw [read] at rd
      obtain rfl := Option.some.inj rd
      obtain rfl := Option.some.inj rd'
      simp
    · rw [Finmap.lookup_insert_of_ne _ e, rd] at rd'
      obtain rfl := Option.some.inj rd'
      exact ⟨rfl, rfl, rfl⟩
  · intro a r rd missing
    exact (missing (keys ▸ (show a ∈ (ts.insert i (Function.update w 6 v)).keys from
      Finmap.mem_of_lookup_eq_some rd))).elim

open PrimaryRBTree in
theorem split_tickets (sub : ∀ i row, ts.lookup i = some row → owned.lookup i = some row) :
    ∃ rest, owned = ts ∪ rest ∧ ts.Disjoint rest ∧ rest.keys = owned.keys \ ts.keys := by
  obtain ⟨part, sep, ks⟩ := restrictRows_partition (h := owned) (rest := ts)
    (S := owned.keys \ ts.keys) Finset.sdiff_subset (Finset.disjoint_left.mpr (fun _ h => (Finset.mem_sdiff.mp h).2)) (by
      intro i miss
      cases hit : ts.lookup i with
      | some w => exact sub i w hit
      | none =>
        by_contra ne
        apply miss
        rw [Finset.mem_sdiff]
        exact ⟨Finmap.mem_keys.mpr (Finmap.mem_iff.mpr (Option.ne_none_iff_exists'.mp ne)),
          fun h => by
            exact (Finmap.lookup_eq_none.mp hit) (Finmap.mem_keys.mp h)⟩)
  exact ⟨_, part.trans (rows_union_comm sep), fun i a b => sep i b a, ks⟩

end DCH.Unified.Bootstrap.Functor
