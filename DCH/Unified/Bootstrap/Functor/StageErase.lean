module

public import DCH.Unified.Bootstrap.Functor.StageAdd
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

open FunctorEpoch CostShadow

variable {ts ts' pool f : Rows 12} {dir : TicketState} {p : Point} {s t : Mem J S}
  {l : Layout j} {desk : EditStore} {cs : List SCall} {u' : Phase M hp j}
variable {a d : RunImage S} {v w : Mem J S} {q : Job S j}

theorem stage_erase (ok : Valid J cp u x amount) (live : p ∈ u.data.live)
    (old : Apart s t) (pin : t.reg (ticketMap J S 18) = .ptr (x.dir.tkAddr (u.book.tag p)))
    (post : CatalogPost t v x u' x.dir x.tickets ts' pool f l desk cs)
    (eq : u'.book = u.book)
    (bank : ∀ k, s.reg (saved J S k) = x.bank k) :
    ∃ w q, ((remember J S).code (guard J S)).Runs v w 2 v.size ∧
      Staged u s w x u' p cs f q ∧ q.pool = pool ∧
      primaryRows q.layout = primaryRows l ∧ q.layout.bank J = l.bank J := by
  obtain ⟨w, run, heap, keep, ptr, line⟩ := remember_runs v
  obtain ⟨regs, first, calls⟩ := stage_ports post.sent old keep bank
  let a : RunImage S := ⟨x.nav, ts' ∪ x.rest, x.slot⟩
  let q : Job S j := ⟨ts', x.dir, l, desk, pool, a, x.lo, x.hi, x.lineOrder⟩
  have book := line_book keep post.book
  have head : w.reg (saved J S 8) = x.lineHead :=
    line.trans ((post.sent.bank 8 (by decide)).trans ((old.bank 8 (by decide)).trans (bank 8)))
  have six : Six x.tickets x.dir u.book.next := ok.six
  refine ⟨w, q, run, ⟨heap.trans post.posted.heapEq, post.posted.dis, post.posted.poolDis,
    post.posted.frame, book, ?_, post.rep, post.shape, post.tidy, post.order, post.last, post.journal,
    ?_, ok.registry_copy post.posted.separate, ?_, ?_, regs, rfl, rfl⟩, rfl, rfl, rfl⟩
  · rw [eq]; exact six.preserve post.same post.keys
  · rw [eq, head]
    exact ok.ready_after_marks post.same post.keys (TicketRep12.closed6 book)
  · rw [eq]; exact live_named u live
  · rw [eq]
    exact stage_args (a := a) regs first calls (ptr.trans (post.sent.addr.trans pin)) rfl rfl

end DCH.Unified.Bootstrap.Functor
