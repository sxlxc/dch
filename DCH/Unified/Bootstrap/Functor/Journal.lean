module

public import DCH.Unified.Bootstrap.Functor.NavJournal
public import DCH.Unified.Bootstrap.Functor.EpochState
public import DCH.Machine.PeakByTime
import Mathlib.Tactic

/-! Consume a primary journal and reclaim its whole allocation pool.
The high-water bound on a primary trace also pays for reclaiming the
journal, with four credits per persistent primary row. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}

open IntervalTree Sentinels.Symbolic CostShadow PrimaryCallList PolyNavZipper

def drain (S : PhysSecondary hp X) : Program S :=
  .seq (port S 8) (polyNavRun S) (freeCallList12 (port S 9) (port S 0) (port S 8))

structure Drained (E : RunContext) (b : RunImage S) (m : RecordKeys.Mutable V)
    (t : RunStore S) (rest : Rows 12) : Prop where
  heap : t.heap = b.owned ∪ rest
  dis : b.owned.Disjoint rest
  nav : SafeNav S b.l.c b.l.e b.l.addr b.l.lo b.l.hi E.lo E.hi E.tk b.l.pg E.point E.tag E.tickets
    b.owned b.l.res E.lines b.slot b.l.root b.l.nodes E.lineHead b.l.order E.lineOrder m
  linked : rootPageLinked m.tree.root
  keys : match m.tree.root with | .empty => True | .live k tr => treeValidKeys E.tag k tr
  isolated : PagesIsolated b.l.addr b.l.pg b.owned b.l.res b.slot (rootNodes m.tree.root)
  extra : ∀ k ref i, b.l.e k ref i = .nil
  valid : BucketMemory.Valid hp.toVerticalHeap E.point m.db
  bounds : validBounds E.tag E.lines m.bounds
  nodes : t.reg (port S 6) = b.l.nodes
  root : t.reg (port S 7) = b.l.root
  nil : t.reg (port S 8) = .nil
  pool : t.reg (port S 9) = .nil
  fb : t.reg (port S 5) = .ptr E.fallback

theorem drain_runs {E : RunContext} {a : RunImage S} {m : RecordKeys.Mutable V}
    {s : RunStore S} {h : Cursors} {pool rest : Rows 12} {book : TicketBook}
    {cs : List RecordKeys.Call} {desk : EditStore}
    (inv : SafeRun E a m s h) (deg : E.degree = degree j)
    (frame : E.frame = pool ∪ rest) (sep : pool.Disjoint rest)
    (lines : E.lines = Finset.range book.next) (tag : E.tag = book.tag)
    (first : h.call = desk.reg 45) (arena : E.poolHead = desk.reg 5)
    (journal : Calls12 E.tk book E.tickets pool desk cs) :
    let z := RecordKeys.run hp.toVerticalHeap E.point j m cs
    let shadow := RecordKeys.run (costHeap D) E.point j (costState m) cs
    ∃ t b work,
      (drain S).Runs s t (work + 4 * pool.keys.card + 2) (runPeak E a b (runArcs cs)) ∧
      Drained E b z.ret.data t rest ∧ shadow.ret.data = costState z.ret.data ∧
      work + b.credit ≤ a.credit + runRate S * shadow.time + runConst S := by
  obtain ⟨ids, chain⟩ := journal.chain
  obtain ⟨order, ar⟩ := journal.pool
  rw [← lines, ← tag, ← first] at chain
  rw [← arena] at ar
  have sub (i row) (rd : pool.lookup i = some row) : E.frame.lookup i = some row := by
    rw [frame, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd]
  obtain ⟨v, b, h', work, run, _, dis, next, _, post, paid, _⟩ :=
    safe_polyNavRun_runs inv deg chain sub
  obtain ⟨t, sweep, out, zero, nil, keep⟩ := next.freePool frame sep ar
  rw [frame, rows_disjoint_union_right] at dis
  have n : port S 6 ≠ port S 9 := by simp [PolyNav.port, Fin.ext_iff]
  have r : port S 7 ≠ port S 9 := by simp [PolyNav.port, Fin.ext_iff]
  refine ⟨t, b, work, (Routine.seq_runs (port S 8) run sweep).mono (by omega)
    (max_le le_rfl run.output_size), ?_, post, paid⟩
  exact ⟨out, dis.2, next.nav, next.linked, next.keys, next.isolated, next.extra, next.valid,
    next.bounds, (keep _ n (by simp [PolyNav.port, Fin.ext_iff])).trans next.nodes,
    (keep _ r (by simp [PolyNav.port, Fin.ext_iff])).trans next.root, nil, zero,
    (keep _ (by simp [PolyNav.port, Fin.ext_iff]) (by simp [PolyNav.port, Fin.ext_iff])).trans next.fb⟩

theorem pay_pool {R : ℕ} {p : Routine R 12} {s t : Store R 12} {work peak : ℕ}
    {prim prim' pool frame : Rows 12} {bank bank' charge baseline : ℕ} (floor : baseline ≤ prim'.keys.card)
    (run : p.Runs s t work peak)
    (before : s.size = prim.keys.card + frame.keys.card)
    (after : t.size = prim'.keys.card + pool.keys.card + frame.keys.card)
    (paid : work + bank' ≤ bank + charge) :
    work + 4 * pool.keys.card + primaryCredit baseline bank' prim' ≤
      primaryCredit baseline bank prim + 5 * charge := by
  have size := run.peak_by_time.output_size
  unfold primaryCredit
  omega

end DCH.Unified.Bootstrap.Functor
