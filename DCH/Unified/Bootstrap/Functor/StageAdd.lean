module

public import DCH.Unified.Bootstrap.Functor.StageArgs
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

theorem stage_add (ok : Valid J cp u x amount) (iss : Issued J u x p ts dir t)
    (old : Apart s t) (sep : ts.Disjoint x.rest)
    (post : CatalogPost t v x u' dir ts ts' pool f l desk cs)
    (eq : u'.book = (u.book.intern p).ret)
    (bank : ∀ k, s.reg (saved J S k) = x.bank k) :
    ∃ w q, (lineStep J S).Runs v w 154 (v.size + 6) ∧
      Staged u s w x u' p cs f q ∧ q.pool = pool ∧
      primaryRows q.layout = primaryRows l ∧ q.layout.bank J = l.bank J := by
  have pb := post.book
  rw [eq] at pb
  have nav := iss.enrolled ok sep post.posted.separate post.same post.keys (TicketRep12.closed6 pb)
  have inc : x.tickets.keys ⊆ ts'.keys := iss.marks.inc.trans post.keys.symm.subset
  obtain ⟨w, a, z, lo, hi, order, run, res⟩ :=
    lineStep_runs ok post.posted.heapEq post.posted.dis post.posted.separate inc
      ((iss.six ok).preserve post.same post.keys) pb nav (post.sent.addr.trans iss.addr)
      (post.sent.flag.trans iss.flag)
      ((post.sent.bank 8 (by decide)).trans ((old.bank 8 (by decide)).trans (bank 8)))
      ((post.sent.bank 10 (by decide)).trans ((old.bank 10 (by decide)).trans (bank 10)))
  have book : BookAt w z u'.book dir := eq.symm ▸ res.book
  obtain ⟨clean, prim⟩ := rebase_primary u' post.rep (.refl _) book res.marks (fun _ _ => rfl)
  let q : Job S j := ⟨z, dir, {l with clean := clean}, desk, pool, a, lo, hi, order⟩
  obtain ⟨regs, first, calls⟩ := stage_ports post.sent old res.keep bank
  have staged : StageBank x q.layout s w := ⟨regs.hdr, regs.node, regs.anchor, regs.bank⟩
  refine ⟨w, q, run, ⟨res.heap, res.dis, post.posted.poolDis, post.posted.frame, book, ?_, prim,
    ?_, ?_, post.order, post.last, post.journal.reticket res.proj, ?_, res.blanks, ?_, ?_,
    staged, res.credit, res.capacity ok⟩, rfl, rfl, rfl⟩
  · rw [eq]; exact res.six
  · exact ⟨post.shape.weight, post.shape.order, post.shape.free⟩
  · exact ⟨post.tidy.header, post.tidy.buckets, post.tidy.slots, post.tidy.scan⟩
  · rw [eq]; exact res.ready ok
  · rw [eq]; exact (u.book.intern_ok p).2.1
  · rw [eq]; exact stage_args staged first calls res.pin res.nodes res.root

end DCH.Unified.Bootstrap.Functor
