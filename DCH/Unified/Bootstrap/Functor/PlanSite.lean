module

public import DCH.Unified.Bootstrap.Functor.Reserve
import Mathlib.Tactic

/-! Produce the insertion site and validate both walks for every choice
of fresh addresses made by the singleton allocation. -/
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

abbrev newAddr (u : Phase M hp j) (dir : TicketState) (p : Point) :=
  dir.tkAddr ((u.book.intern p).ret.tag p)

structure Located (u : Phase M hp j) (x : Image S j) (p : Point) (dir : TicketState)
    (site : AddSite x.layout.metadata ts (newAddr u dir p)) : Prop where
  header : site.header = x.layout.header
  anchor : site.anchor = x.layout.anchor
  last : x.last = .ptr site.last
  prefixPath : RankPrefix x.layout.metadata (degree j) site.first site.ids site.stop site.size
  count : site.ids.length = (consumed x.layout.ranks).length
  moves : site.moved = (walkers x.layout).map (ticketDir u.book x.dir.tkAddr).base
  bound : site.moved.length ≤ ((consumed x.layout.ranks).map scanMass).sum

theorem Issued.locate (iss : Issued J u x p ts dir t) (ok : Valid J cp u x amount)
    (fresh : p ∉ u.data.live) :
    ∃ site : AddSite x.layout.metadata ts (newAddr u dir p), Located u x p dir site := by
  obtain ⟨_, rep⟩ := iss.primary
  obtain ⟨site, hdr, end_, move, last, path, len, _⟩ :=
    rep.addSite (u.book.intern_ok p).2.1 fresh
      ((walkers x.layout).map (ticketDir u.book x.dir.tkAddr).base)
  refine ⟨site, hdr, end_, last, path, len.trans (cut_plan _ ok.primary.schedule.2).1.symm, move, ?_⟩
  rw [move, List.length_map]
  exact walkers_bound ok

theorem first_null (ok : Valid J cp u x amount)
    {row : Fin 12 → Word} (read : x.layout.metadata.lookup x.layout.header = some row) :
    ∀ r, x.layout.metadata.lookup (match row 0 with | .ptr i => i | _ => x.layout.anchor)
      = some r → r 2 = .nil := by
  obtain ⟨w, rd, _, _, path⟩ := ok.primary.path
  obtain rfl := Option.some.inj (rd.symm.trans read)
  have nil : w 0 = .nil → ∀ r, x.layout.metadata.lookup x.layout.anchor = some r → r 2 = .nil := by
    intro empty
    have eq := path.info.1
    have no : x.layout.scan = [] := by
      cases h : x.layout.scan with
      | nil => rfl
      | cons => rw [h, empty, Arena.front_cons] at eq; contradiction
    have s := ok.primary.spine
    rw [show x.layout.spine = x.layout.beforeScan by simp [Layout.spine, Layout.beforeScan, no]] at s
    exact end_nil s (by simp [Layout.beforeScan])
  generalize h : w 0 = z at path ⊢
  generalize w 1 = last at path
  generalize x.layout.points = ps at path
  generalize x.layout.scan = ids at path
  generalize x.layout.clean = clean at path
  cases path with
  | nil => exact nil h
  | cons read _ back =>
    intro r rd'
    obtain rfl := Option.some.inj (rd'.symm.trans read)
    exact back

theorem lifted_rank {m m' extra : Rows 12} {i stop size hdr : ℕ} {ids spine : List ℕ}
    (path : RankPrefix m (degree j) i ids stop size) (keep : Keeps m m' hdr)
    (start : Arena.front spine .nil = .ptr i) (links : Arena.SpineAt 2 m spine)
    (out : hdr ∉ spine) : RankPrefix (m' ∪ extra) (degree j) i ids stop size := by
  apply rank_kept path _ start links out
  intro k r rd
  obtain ⟨w, read, same⟩ := keep k r rd
  exact ⟨w, by rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some read), read], same⟩

variable {site : AddSite x.layout.metadata ts (newAddr u dir p)}

theorem Located.keep (loc : Located u x p dir site) (ok : Valid J cp u x amount)
    {v : AddStore J} (sub : ∀ i ∈ x.layout.metadata, i ∈ v.heap) :
    Keeps x.layout.metadata
      (reserved J v x.layout.metadata site.header site.anchor (newAddr u dir p) (site.row 0))
      x.layout.header := by
  have rd := site.read
  rw [loc.header] at rd
  rw [loc.header, loc.anchor]
  refine reserve_keeps sub (first_null ok rd) ?_
  rcases site.next with h | ⟨i, _, ptr⟩
  · exact .inl h
  · exact .inr ⟨i, ptr⟩

theorem Located.rank (loc : Located u x p dir site) (ok : Valid J cp u x amount)
    {m f : Rows 12} (keep : Keeps x.layout.metadata m x.layout.header) :
    RankPrefix (m ∪ f) (degree j) site.first site.ids site.stop site.size := by
  have links := ok.primary.spine
  have nd := ok.primary.unique
  unfold Layout.spine at links nd
  obtain ⟨⟨r, rd, start⟩, tail⟩ := links
  have read := site.read
  rw [loc.header] at read
  have eq := Option.some.inj (rd.symm.trans read)
  rw [eq] at start
  exact lifted_rank loc.prefixPath keep (start.symm.trans site.firstPtr) tail (List.nodup_cons.mp nd).1

end DCH.Unified.Bootstrap.Functor
