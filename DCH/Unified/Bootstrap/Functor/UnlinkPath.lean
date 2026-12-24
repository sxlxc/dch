module

public import DCH.Unified.Bootstrap.Functor.UnlinkMarks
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


open JoinDelete.Physical (Directory)
variable {v w : Slot j} {p q : Point} {i k : ℕ} {r : Fin 12 → Word} {m rest f : Rows 12}
  {z : Site v p (x.dir.tkAddr (u.book.tag p)) x.layout.metadata x.tickets}


theorem Selected.book (sel : Selected u x p v z) (ok : Valid J cp u x amount) :
    TicketRep12 z.cleaned u.book x.root x.count x.power x.allHead x.dir := by
  apply ok.book.updateExtra sel.keys.2
  apply Finmap.ext_lookup
  intro a
  rw [Barrier.projectN_lookup, Barrier.projectN_lookup, Site.cleaned]
  by_cases eq : a = x.dir.tkAddr (u.book.tag p)
  · subst a
    rw [Finmap.lookup_insert, z.ticketRead]
    apply congrArg some
    ext k
    exact markRow_other _ _ _ _ _ (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)
  · rw [Finmap.lookup_insert_of_ne _ eq]

theorem Selected.path (sel : Selected u x p v z) (ok : Valid J cp u x amount) :
    ∃ clean, (∃ row, z.meta.lookup x.layout.header = some row ∧
      row 3 = firstSlot x.layout.ranks.flatten ∧ row 4 = .nil ∧
      LivePath12 (ticketDir u.book x.dir.tkAddr) z.meta z.cleaned .nil (row 0) (row 1)
        (x.layout.points.filter (· != p)) (shortened x.layout z.cell) clean) ∧ BlankMarks clean := by
  obtain ⟨_, read, active, nil, chain⟩ := sel.new_head ok
  obtain ⟨clean, path, blank⟩ := (sel.marks ok).realize (sel.book ok)
    (fun _ h => (ok.scan_named (List.mem_filter.mp h).1).2) (sel.survivors ok)
    (ok.primary.nodup.filter _) chain (sel.no_strays ok)
  exact ⟨_, ⟨_, read, active, nil, path⟩, blank⟩

theorem Selected.closed (sel : Selected u x p v z) (ok : Valid J cp u x amount)
    {T : Finset ℕ} (tickets : z.cleaned.keys ⊆ T) (rows : x.layout.owned.keys ⊆ T)
    (inside : z.meta.keys ⊆ T) : Closed10 T z.meta := by
  obtain ⟨clean, path, _⟩ := sel.path ok
  exact closed_metadata (l₀ := peeled x z clean) rfl (sel.tidy ok clean)
    (by rw [peeled_spine ok]; exact sel.spine ok)
    (by rw [peeled_spine ok]; exact (sel.unique ok).2)
    (sel.levels ok) (sel.slots ok) path tickets rows inside

theorem Valid.rest_closed (ok : Valid J cp u x amount) : Closed10 x.owned.keys x.rest := by
  obtain ⟨_, _, _, _, path⟩ := ok.primary.path
  have inc := path.info.2.2.2.1
  intro i r rd k a ptr
  have miss : i ∉ x.layout.clean := by
    intro mem
    exact ok.separate i (Finmap.mem_keys.mp (inc ▸ Finmap.mem_keys.mpr mem)) (Finmap.mem_of_lookup_eq_some rd)
  have hx := ok.cleanClosure i r (by rw [Finmap.lookup_union_right miss, rd]) k a ptr
  rwa [Finmap.keys_union, inc, ← Finmap.keys_union] at hx

end DCH.Unified.Bootstrap.Functor
