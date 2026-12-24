module

public import DCH.Unified.Bootstrap.Functor.Six
public import DCH.Unified.Bootstrap.Functor.LineBounds
public import DCH.Unified.Bootstrap.Functor.LineIsolated
import Mathlib.Tactic

/-! Enrol exactly one line on a dictionary miss. The new registry rows
are part of the navigation heap and its persistent release chain. -/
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


open PolyNavZipper PolyNavAlloc
variable {p : Point} {ts frame : Rows 12} {dir : TicketState} {s : Mem J S}

def Enrolled (b : TicketBook) (idx : Sentinels.Symbolic.Mutable V)
    (a : RunImage S) (ts : Rows 12) (dir : TicketState)
    (lo hi : ℕ → ℕ) (head : Word) (order : List ℕ) (n : ℕ) :=
  NavRep S a.l.c a.l.e a.l.addr a.l.lo a.l.hi lo hi dir.tkAddr a.l.pg b.decode b.tag ts a.owned
    a.l.res (Finset.range n) a.slot a.l.root a.l.nodes head a.l.order order
    (RecordKeys.Mutable.named b.tag idx)

structure LineResult (u : Phase M hp j) (x : Image S j) (p : Point) (dir : TicketState)
    (ts : Rows 12) (a : RunImage S) (ts' : Rows 12) (lo hi : ℕ → ℕ) (order : List ℕ)
    (s t : Mem J S) (frame : Rows 12) : Prop where
  heap : t.heap = a.owned ∪ frame
  dis : a.owned.Disjoint frame
  keep : LineKeep s t
  pin : t.reg (saved J S 10) = .ptr (dir.tkAddr ((u.book.intern p).ret.tag p))
  book : BookAt t ts' (u.book.intern p).ret dir
  keys : ts'.keys = ts.keys
  proj : Barrier.projectN 6 ts' = Barrier.projectN 6 ts
  marks : MarkExtension ts ts'
  nav : Enrolled (u.book.intern p).ret u.data.idx a ts' dir lo hi (t.reg (saved J S 8)) order
    (u.book.intern p).ret.next
  iso : PagesIsolated a.l.addr a.l.pg a.owned a.l.res a.slot
    (rootNodes (RecordKeys.Mutable.named (u.book.intern p).ret.tag u.data.idx).tree.root)
  extra : ∀ k ref i, a.l.e k ref i = .nil
  root : a.l.root = x.nav.root
  nodes : a.l.nodes = x.nav.nodes
  credit : a.credit = x.runImage.credit
  blanks : PolyFleet.RegistryBlanks a.l.c a.owned
  six : Six ts' dir (u.book.intern p).ret.next

theorem line_book {t : Mem J S} {b} (keep : LineKeep s t) (book : BookAt s ts b dir) :
    BookAt t ts b dir := by
  unfold BookAt
  rw [keep.bank 0 (by decide) (by decide), keep.bank 1 (by decide) (by decide),
    keep.bank 2 (by decide) (by decide), keep.bank 3 (by decide) (by decide)]
  exact book

set_option maxHeartbeats 500000 in
theorem lineStep_runs (ok : Valid J cp u x amount)
    (heap : s.heap = (ts ∪ x.rest) ∪ frame) (dis : (ts ∪ x.rest).Disjoint frame)
    (sep : ts.Disjoint x.rest) (inc : x.tickets.keys ⊆ ts.keys)
    (six : Six ts dir u.book.next)
    (book : BookAt s ts (u.book.intern p).ret dir)
    (nav : Enrolled (u.book.intern p).ret u.data.idx ⟨x.nav, ts ∪ x.rest, x.slot⟩ ts dir
      x.lo x.hi x.lineHead x.lineOrder u.book.next)
    (arg : s.reg (ticketMap J S 18) = .ptr (dir.tkAddr ((u.book.intern p).ret.tag p)))
    (flag : s.reg (ticketMap J S 25) = if p ∈ u.book.domain then .nil else .scalar 1)
    (head : s.reg (saved J S 8) = x.lineHead) (nil : s.reg (saved J S 10) = .nil) :
    ∃ t a ts' lo hi order, (lineStep J S).Runs s t 154 (s.size + 6) ∧
      LineResult u x p dir ts a ts' lo hi order s t frame := by
  have ext := (u.book.intern_ok p).1
  have iso := ok.ticket_isolated sep inc (TicketRep12.closed6 book)
  rw [← named_extension u ext] at iso
  by_cases was : p ∈ u.book.domain
  · rw [ite_eq_left was] at flag
    obtain ⟨t, run, same, keep, pin, line⟩ := line_hit s flag nil
    refine ⟨t, ⟨x.nav, ts ∪ x.rest, x.slot⟩, ts, x.lo, x.hi, x.lineOrder, run,
      same.trans heap, dis, keep, pin.trans arg, line_book keep book, rfl, rfl,
      ⟨Finset.Subset.refl _, ?_, ?_⟩, ?_, iso, ok.extra, rfl, rfl, rfl, ok.registry_copy sep, ?_⟩
    · intro i w w' rd rd'; rw [rd] at rd'; obtain rfl := Option.some.inj rd'; exact ⟨rfl, rfl, rfl⟩
    · exact fun _ _ rd no => (no (Finmap.mem_of_lookup_eq_some rd)).elim
    · rw [line, head, show (u.book.intern p).ret.next = u.book.next by rw [intern_hit was]]
      exact nav
    · rw [show (u.book.intern p).ret.next = u.book.next by rw [intern_hit was]]; exact six
  rw [ite_eq_right was] at flag
  obtain ⟨v, vin, addr, chain, finish⟩ := line_miss s flag nil
  obtain ⟨different, point⟩ := fresh_line_args ok was book
  obtain ⟨tag, next⟩ := intern_miss was
  rw [arg, tag] at addr
  unfold Enrolled at nav
  obtain ⟨z, c, l, h, ts', owned, row, call, out, dz, read, eq, _, _, rep, _, same,
    rt, rh, _, _, fresh⟩ := safe_allocLineRec_runs S v (vin.trans heap) dis (SafeNav.protect nav (ok.registry_copy sep))
      (Finset.notMem_range_self) (new_line_zero u ext) different point addr (chain.trans head)
  obtain ⟨t, run, ht, keep, pin, line⟩ := finish z call
  obtain ⟨newBook, keys, proj, marks⟩ := line_link book read eq
  let a : RunImage S := ⟨{x.nav with c := c, e := Registry.Native.moreExtra x.nav.e (.line u.book.next)},
    owned, x.slot⟩
  refine ⟨t, a, ts', Function.update x.lo u.book.next l, Function.update x.hi u.book.next h,
    u.book.next :: x.lineOrder, run, ht.trans out, dz, keep, ?_, line_book keep newBook, keys, proj,
    marks, ?_, ?_, PolyNavPutStep.moreExtra_nil ok.extra _, rfl, rfl, rfl, rep.bkt.blanks, ?_⟩
  · rw [pin, rt, tag]
  · unfold Enrolled
    rw [line, rh, next, Finset.range_add_one]
    exact rep.forget
  · have hit : dir.tkAddr u.book.next ∈ ts'.keys := keys.symm ▸ Finmap.mem_of_lookup_eq_some read
    refine isolate_change nav iso (keys.symm ▸ nav.ticketsDisjStruct)
      newBook.closed6 rep.ticketsSub ?_ ?_
    · exact fun i hi no => same i hi (fun e => no (e.symm ▸ hit))
    · intro i hi w rd f k ptr
      exact (fresh i hi w rd f k ptr).imp_right (fun e : k = dir.tkAddr u.book.next => e.symm ▸ hit)

  · rw [next]; exact six.enroll eq

end DCH.Unified.Bootstrap.Functor
