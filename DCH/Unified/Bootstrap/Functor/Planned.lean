module

public import DCH.Unified.Bootstrap.Functor.PlanSite
import Mathlib.Tactic

/-! Plan both rank and owner traversals after the machine has allocated
the new ticket and the singleton. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


variable {p : Point} {ts : Rows 12} {dir : TicketState} {t : Mem J S}
  {site : AddSite x.layout.metadata ts (newAddr u dir p)}

theorem Valid.scan_named (ok : Valid J cp u x amount) {q : Point} (mem : q ∈ x.layout.points) :
    q ∈ u.data.live ∧ q ∈ u.book.domain := by
  have live : q ∈ u.data.live := by
    change q ∈ u.data.frame.epoch.lines
    rw [← ok.primary.live]
    exact List.mem_toFinset.mpr mem
  exact ⟨live, live_named u live⟩

theorem Valid.scan_unique (ok : Valid J cp u x amount) :
    (x.layout.points.map (ticketDir u.book x.dir.tkAddr).base).Nodup := by
  apply List.Nodup.map_on _ ok.primary.nodup
  intro q hq w hw e
  exact ticket_injective ok.book (ok.scan_named hq).2 (ok.scan_named hw).2 e

theorem Issued.marked_read (iss : Issued J u x p ts dir t) (ok : Valid J cp u x amount)
    (fresh : p ∉ u.data.live) {v : AddStore J} {q : Point} (hq : q ∈ x.layout.points)
    {m : Rows 12} (keep : Keeps x.layout.metadata m x.layout.header)
    (loc : Located u x p dir site) :
    OwnerRead (ticketDir u.book x.dir.tkAddr) m
      (marked J v ts (newAddr u dir p) site.entry) site.ids.length (selected x.layout) q := by
  obtain ⟨live, dom⟩ := ok.scan_named hq
  have ne : x.dir.tkAddr (u.book.tag q) ≠ newAddr u dir p := by
    rw [← iss.stable q dom]
    intro eq
    have same := ticket_injective iss.book
      ((u.book.intern_ok p).1.old dom) (u.book.intern_ok p).2.1 eq
    exact fresh (same ▸ live)
  obtain ⟨base, slot, row, k, rd, own, read, lev, test⟩ := owner_reads ok hq
  obtain ⟨w, rw', rank, _⟩ := keep _ _ read
  refine ⟨base, slot, w, k, ?_, own, rw', rank.trans lev, loc.count.symm ▸ test⟩
  change (marked J v ts (newAddr u dir p) site.entry).lookup (x.dir.tkAddr (u.book.tag q)) = _
  rw [marked, Finmap.lookup_insert_of_ne _ ne, iss.ids _ (ok.book.tkSpec q dom).1]
  exact rd

theorem Issued.planned (iss : Issued J u x p ts dir t) (ok : Valid J cp u x amount)
    (fresh : p ∉ u.data.live) (loc : Located u x p dir site)
    {f : Rows 12} {r : AddStore J} {base : ℕ}
    (a : Seed J (u.book.intern p).ret dir.tkAddr j base p ts x.layout.metadata f r) :
    ∃ out, Planned J a site out := by
  have sub : ∀ i ∈ x.layout.metadata, i ∈ a.v.heap := by
    intro i hi
    rw [a.heap]
    exact Finmap.mem_union.mpr (.inl hi)
  have keep := loc.keep ok sub
  obtain ⟨w, rd, _, _, path⟩ := ok.primary.path
  have read := site.read
  rw [loc.header] at read
  rw [Option.some.inj (rd.symm.trans read)] at path
  have miss : x.layout.header ∉ x.layout.scan := by
    have nd := (List.nodup_cons.mp ok.primary.unique).1
    exact fun m => nd (List.mem_append_right _ (List.mem_reverse.mpr m))
  obtain ⟨out, walk⟩ := owner_walk path (scratchAddr J a.v)
    (fun i hi r hr => by
      obtain ⟨w, rw', _, fields, _⟩ := keep i r hr
      exact ⟨w, rw', fields (fun e => miss (e ▸ hi))⟩)
    ok.scan_unique (fun q hq => iss.marked_read (v := a.v) ok fresh hq keep loc)
  refine ⟨out, loc.rank ok keep, ?_⟩
  rw [loc.moves]
  exact walk

end DCH.Unified.Bootstrap.Functor
