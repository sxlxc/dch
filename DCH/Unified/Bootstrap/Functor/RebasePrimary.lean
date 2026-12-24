module

public import DCH.Unified.Bootstrap.Functor.RebasePath
public import DCH.Unified.Bootstrap.Functor.EpochState
import Mathlib.Tactic

/-! The whole primary remains represented when a dictionary grows. Only
the predicted result of scrubbing the live path changes in its layout. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


variable {old newRows prim : Rows 12} {b b' : TicketBook} {tk : ℕ → ℕ}
  {rt count power hd : Word} {dir : TicketState} {l : Layout j} {head : Word}

theorem live_named (u : Phase M hp j) {p : Point} (live : p ∈ u.data.live) : p ∈ u.book.domain := by
  obtain ⟨s, ps, sc, cs, tm, prim, eq, tr, scope⟩ := u.data.history
  apply scope
  apply tr.plain.live
  rw [eq]
  exact live

theorem ticket_injective (book : TicketRep12 newRows b' rt count power hd dir)
    {p q : Point} (hp : p ∈ b'.domain) (hq : q ∈ b'.domain)
    (same : dir.tkAddr (b'.tag p) = dir.tkAddr (b'.tag q)) : p = q := by
  obtain ⟨r, rd, x, y, _⟩ := book.pointAt12 hp
  obtain ⟨s, rs, x', y', _⟩ := book.pointAt12 hq
  rw [same, rs] at rd
  obtain rfl := Option.some.inj rd
  exact Prod.ext (Word.scalar.inj (x.symm.trans x')) (Word.scalar.inj (y.symm.trans y'))

theorem rebase_primary (u : Phase M hp j)
    (ok : PrimaryRep12 J u.data.frame u.book tk old prim head l)
    (ext : u.book.Extends b') (book : TicketRep12 newRows b' rt count power hd dir)
    (marks : MarkExtension old newRows)
    (same : ∀ p ∈ u.book.domain, dir.tkAddr (b'.tag p) = tk (u.book.tag p)) :
    ∃ clean, PrimaryRep12 J (u.data.rebase ext).frame b' dir.tkAddr newRows prim head
      {l with clean := clean} := by
  have known (p) (mem : p ∈ l.points) : p ∈ u.book.domain :=
    live_named u (by change p ∈ u.data.frame.epoch.lines; rw [← ok.live]; exact List.mem_toFinset.mpr mem)
  obtain ⟨row, read, first, free, path⟩ := ok.path
  obtain ⟨clean, path', blank⟩ :=
    rebase_path (d' := ticketDir b' dir.tkAddr) path marks ok.reset (fun p m => same p (known p m))
      (fun p m => by
        obtain ⟨w, rw', x, y, _⟩ := book.pointAt12 (ext.old (known p m))
        exact ⟨w, rw', x, y⟩)
  refine ⟨clean, ok.large, ok.heap, ok.separate, ok.root, ok.spine, ok.unique, ok.keys, ok.count,
    ok.fit, ok.table, ok.routes, rebase_slots ok.slots ext marks.inc same, ok.matchesFrame, ok.weight,
    ok.unused, ok.available, ok.live, ok.nodup, ok.length, ⟨row, read, first, free, path'⟩, blank, ?_⟩
  intro p hp
  obtain ⟨v, rd, _⟩ := book.pointAt12 hp
  refine ⟨v, rd, ?_⟩
  change (if p ∈ u.data.frame.epoch.lines then
    ∃ w ∈ l.ranks.flatten, p ∈ w.live ∧ v 7 = .ptr (w.handle p) ∧ v 8 = .ptr w.addr ∧
      ∃ i, (p, i) ∈ l.points.zip l.scan ∧ v 9 = .ptr i
    else v 7 = .nil ∧ v 8 = .nil ∧ v 9 = .nil)
  split
  next live =>
    have h := live_named u live
    obtain ⟨w, rw', has⟩ := ok.marks p h
    rw [ite_eq_left live] at has
    obtain ⟨a, b, c⟩ := marks.same _ w v rw' ((same p h) ▸ rd)
    rw [a, b, c]
    exact has
  next dead =>
    have outside (q) (hq : q ∈ l.points) :
        (ticketDir b' dir.tkAddr).base q ≠ dir.tkAddr (b'.tag p) := by
      intro e
      have eq := ticket_injective book (ext.old (known q hq)) hp e
      apply dead
      rw [← ok.live, ← eq]
      exact List.mem_toFinset.mpr hq
    exact blank _ v ((path_untouched path' outside).trans rd)

theorem extend_marks (inc : old.keys ⊆ newRows.keys)
    (same : ∀ i ∈ old.keys, ∀ r r', old.lookup i = some r → newRows.lookup i = some r' →
      ∀ k : Fin 6, r' (Fin.natAdd 6 k) = r (Fin.natAdd 6 k))
    (fresh : ∀ i ∈ newRows.keys \ old.keys, ∀ r', newRows.lookup i = some r' →
      ∀ k : Fin 6, r' (Fin.natAdd 6 k) = .nil) : MarkExtension old newRows := by
  refine ⟨inc, ?_, ?_⟩
  · intro i r r' rd rd'
    have h := same i (Finmap.mem_of_lookup_eq_some rd) r r' rd rd'
    exact ⟨h 1, h 2, h 3⟩
  · intro i r rd miss
    have h := fresh i (Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd, miss⟩) r rd
    exact ⟨h 1, h 2, h 3⟩

end DCH.Unified.Bootstrap.Functor
