module

public import DCH.Unified.Bootstrap.Functor.Fallback
public import DCH.Unified.Bootstrap.Functor.Journal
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


open PolyNavZipper FunctorEpoch
variable {b : TicketBook} {ts : Rows 12} {dir : TicketState} {a : RunImage S}
    {lo hi : ℕ → ℕ} {head : Word} {order : List ℕ} {idx : Sentinels.Symbolic.Mutable V}

structure Ready (b : TicketBook) (a : RunImage S) (ts : Rows 12) (dir : TicketState)
    (lo hi : ℕ → ℕ) (head : Word) (order : List ℕ) (m : RecordKeys.Mutable V) : Prop where
  nav : NavRep S a.l.c a.l.e a.l.addr a.l.lo a.l.hi lo hi dir.tkAddr a.l.pg b.decode b.tag ts a.owned
    a.l.res (Finset.range b.next) a.slot a.l.root a.l.nodes head a.l.order order m
  iso : PagesIsolated a.l.addr a.l.pg a.owned a.l.res a.slot (rootNodes m.tree.root)
  extra : ∀ k ref i, a.l.e k ref i = .nil
  linked : rootPageLinked m.tree.root
  keys : match m.tree.root with | .empty => True | .live k tr => treeValidKeys b.tag k tr
  db : BucketMemory.Valid hp.toVerticalHeap b.decode m.db
  bounds : validBounds b.tag (Finset.range b.next) m.bounds

theorem Valid.extended_db (ok : Valid J cp u x amount) (ext : u.book.Extends b) :
    BucketMemory.Valid hp.toVerticalHeap b.decode u.data.idx.db := by
  refine ⟨ok.db.1, ok.db.2.1, fun p v => ?_⟩
  rw [ok.db.2.2 p v]
  apply exists_congr
  intro i
  apply and_congr_right
  intro own
  exact Iff.of_eq <| congrArg (· = p) (ext.decode i ((RecordCatalog.scope u.data).2.2.1.scoped_ i v own)).symm

theorem ready_named (ok : Valid J cp u x amount) (ext : u.book.Extends b)
    (nav : Enrolled b u.data.idx a ts dir lo hi head order b.next)
    (iso : PagesIsolated a.l.addr a.l.pg a.owned a.l.res a.slot
      (rootNodes (RecordKeys.Mutable.named b.tag u.data.idx).tree.root))
    (extra : ∀ k ref i, a.l.e k ref i = .nil) :
    Ready b a ts dir lo hi head order (RecordKeys.Mutable.named b.tag u.data.idx) := by
  refine ⟨nav, iso, extra, ?_, ?_, ok.extended_db ext, ?_⟩
  · rw [named_extension u ext]; exact ok.linked
  · simp only [RecordKeys.Mutable.named, RecordKeys.State.named]
    cases u.data.idx.tree.root with
    | empty => trivial
    | live k tr => exact treeValidKeys_of_named _ k tr
  · intro i _
    exact ⟨RecordKeys.Key.named_valid _ _, RecordKeys.Key.named_valid _ _⟩

theorem LineResult.ready {p : Point} {ts' frame : Rows 12} {s t : Mem J S}
    (result : LineResult u x p dir ts a ts' lo hi order s t frame) (ok : Valid J cp u x amount) :
    let b := (u.book.intern p).ret
    Ready b a ts' dir lo hi (t.reg (saved J S 8)) order (RecordKeys.Mutable.named b.tag u.data.idx) :=
  ready_named ok (u.book.intern_ok p).1 result.nav result.iso result.extra

theorem Valid.ready_after_marks (ok : Valid J cp u x amount) (same : SameTicketFields x.tickets ts)
    (keys : ts.keys = x.tickets.keys) (cl : Closed6 ts.keys ts) :
    Ready u.book ⟨x.nav, ts ∪ x.rest, x.slot⟩ ts x.dir x.lo x.hi x.lineHead x.lineOrder
      (RecordKeys.Mutable.named u.book.tag u.data.idx) := by
  have sep : ts.Disjoint x.rest := fun i hi => ok.separate i
    (Finmap.mem_keys.mp (keys ▸ Finmap.mem_keys.mpr hi))
  exact ready_named ok (.refl _) (ok.marks_nav same keys cl)
    (ok.ticket_isolated sep keys.symm.subset cl) ok.extra

end DCH.Unified.Bootstrap.Functor
