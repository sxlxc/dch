module

public import DCH.Unified.Bootstrap.Functor.PublishSpan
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

variable {b : TicketBook} {tk : ℕ → ℕ} {ts : Rows 12}
  {rt cnt pow hd : Word} {dir : TicketState}
  {d : Controls} {q : Payload j} {l : Tier j} {s : AddStore J}
  {z : Operand} {o c : Rows 12} {cs : List IntervalTree.Sentinels.Symbolic.RecordKeys.Call}

variable {p : Point} {t : Mem J S} {out f m : Rows 12}
  {site : AddSite x.layout.metadata ts (newAddr u dir p)}
  {a : Seed J (u.book.intern p).ret dir.tkAddr j u.data.frame.fresh p ts x.layout.metadata
    (x.layout.owned ∪ (x.rest ∪ f)) s}
  {pre todo : List (List (Slot j))} {used todoIds : List ℕ}

variable {e : u.data.frame.Addition p} {v : Slot j} {y : AddStore J}
  {part : AddPartition J e site (consumed x.layout.ranks) (x.rest ∪ f) a}



theorem relocate_slots {vs : List (Slot j)} {keys : Finset ℕ}
    (rep : Slots12 J b tk keys m vs o) (keep : LinksKept m out vs) :
    Slots12 J b tk keys out vs o := by
  induction rep with
  | nil => exact .nil
  | cons st lk dc db _ ih =>
    exact .cons st (move_descriptor keep List.mem_cons_self lk)
      dc db (ih (fun _ hv => keep _ (.tail _ hv)))

theorem FinalCarry.slots (final : FinalCarry a site e part m) (ok : Valid J cp u x amount)
    (iss : Issued J u x p ts dir t) (loc : Located u x p dir site)
    (ins : Installed J (u.book.intern p).ret dir.tkAddr part.markedRows part.target y v c cs)
    (clean : Rows 12) :
    Slots12 J (u.book.intern p).ret dir.tkAddr part.markedRows.keys (publishedRows m part v)
      (published x.layout v).flatten (posted m part v clean).owned ∧
    (posted m part v clean).owned.Disjoint (publishedRows m part v) := by
  obtain ⟨eq, separate, _⟩ := final.rows ok loc v
  have dis := ins.sep
  rw [eq] at dis
  rw [rows_disjoint_union_left] at dis
  simp only [rows_disjoint_union_right] at dis
  obtain ⟨⟨_, _, mdC, mdB, _⟩, _, _, pc, pb, _⟩ := dis
  have sub : x.tickets.keys ⊆ part.markedRows.keys := by
    rw [(planned_book iss.book part.plan).2]
    exact iss.marks.inc
  have tail : Slots12 J u.book x.dir.tkAddr x.tickets.keys x.layout.metadata
      (pending x.layout.ranks).flatten (pendingRows x.layout) := final.state.slots ok
  have remaining := relocate_slots (rebase_slots tail (u.book.intern_ok p).1 sub iss.stable)
    (final.kept ok loc v)
  have fresh : v.addr ∈ publishedRows m part v := by
    rw [show v.addr = scratchAddr J a.v from ins.address]
    exact Finmap.mem_of_lookup_eq_some (final.entry v)
  have lk : v.Links (publishedRows m part v) (firstSlot (pending x.layout.ranks).flatten) := by
    obtain ⟨r, rd, rest⟩ := ins.links
    rw [eq, Finmap.lookup_union_left fresh] at rd
    rw [← final.active]
    exact ⟨_, rd, rest⟩
  rw [published_flatten]
  refine ⟨.cons ins.stored lk (rows_disjoint_union_right.mpr ⟨(rows_disjoint_union_right.mp ins.trees).1,
    rows_disjoint_comm pc⟩) (rows_disjoint_comm pb) remaining, rows_disjoint_comm ?_⟩
  exact rows_disjoint_union_right.mpr ⟨mdC, rows_disjoint_union_right.mpr ⟨mdB, separate⟩⟩

theorem nodup_extend {xs ys zs : List ℕ} {i k : ℕ}
    (nd : (xs ++ ys ++ zs).Nodup) (out : i ∉ xs ++ ys ++ zs) (miss : k ∉ xs ++ ys ++ zs)
    (ne : k ≠ i) : (xs ++ i :: (zs ++ [k])).Nodup := by
  simp only [List.mem_append, not_or] at out miss
  obtain ⟨left, right, sep⟩ := List.nodup_append.mp nd
  refine List.nodup_append.mpr ⟨(List.nodup_append.mp left).1, List.nodup_cons.mpr ⟨?_, ?_⟩, ?_⟩
  · simp [out.2, ne.symm]
  · refine List.nodup_append.mpr ⟨right, by simp, ?_⟩
    intro a ha b hb eq
    obtain rfl := List.mem_singleton.mp hb
    exact miss.2 (eq ▸ ha)
  · intro a ha b hb eq
    subst b
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | h | rfl
    · exact out.1.1 ha
    · exact sep _ (List.mem_append_left _ ha) _ h rfl
    · exact miss.1.1 ha

theorem posted_unique (ok : Valid J cp u x amount) (ins : Installed J (u.book.intern p).ret dir.tkAddr part.markedRows part.target y v c cs)
    (clean : Rows 12) : (posted m part v clean).spine.Nodup := by
  have nd := ok.primary.unique
  have res := seed_reservation a site
  have dt := res.dest
  have ct := res.cell
  rw [← Finmap.mem_keys, ok.primary.keys, List.mem_toFinset] at dt ct
  rw [ok.cut_spine] at nd dt ct
  rw [posted_spine, show v.addr = scratchAddr J a.v from ins.address]
  exact nodup_extend (xs := x.layout.header :: x.layout.buckets)
    (ys := ids (consumed x.layout.ranks).flatten) nd dt ct res.apart

end DCH.Unified.Bootstrap.Functor
