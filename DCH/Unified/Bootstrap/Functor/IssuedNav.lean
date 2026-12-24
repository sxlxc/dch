module

public import DCH.Unified.Bootstrap.Functor.NavTransport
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


variable {p : Point} {ts : Rows 12} {dir : TicketState} {t : Mem J S}

theorem Issued.navigation (iss : Issued J u x p ts dir t) (ok : Valid J cp u x amount)
    (sep : ts.Disjoint x.rest) :
    let b := (u.book.intern p).ret
    NavRep S x.nav.c x.nav.e x.nav.addr x.nav.lo x.nav.hi x.lo x.hi dir.tkAddr x.nav.pg
      b.decode b.tag ts (ts ∪ x.rest) x.nav.res (Finset.range u.book.next) x.slot
      x.nav.root x.nav.nodes x.lineHead x.nav.order x.lineOrder
      (RecordKeys.Mutable.named b.tag u.data.idx) := by
  dsimp only
  have ext := (u.book.intern_ok p).1
  rw [named_extension u ext]
  refine move_nav ok.nav ok.separate sep iss.marks.inc (TicketRep12.closed6 iss.book)
    (iss.points ok) (fun i mem => ext.decode i (Finset.mem_range.mp mem)) ?_ ?_ ?_
  · intro i mem
    rw [ext.decode i (Finset.mem_range.mp mem)]
    unfold RecordKeys.Row.ofPoint powers
    rw [ext.tag _ (ok.old_line mem).1]
  · intro i mem
    obtain ⟨known, tag⟩ := ok.old_line mem
    have st := iss.stable _ known
    rw [ext.tag _ known, tag] at st
    exact st
  · intro i mem w rd
    have addr := point_id ok.book (ok.nav.lineBounds i mem).2.2.2.1
    exact ⟨w, (iss.ids _ addr).trans rd, rfl⟩

theorem Valid.marks_nav (ok : Valid J cp u x amount)
    (same : SameTicketFields x.tickets ts) (keys : ts.keys = x.tickets.keys)
    (cl : Closed6 ts.keys ts) :
    x.navigation u ts := by
  have sep : ts.Disjoint x.rest := fun i hi => ok.separate i
    (Finmap.mem_keys.mp (keys ▸ Finmap.mem_keys.mpr hi))
  refine move_nav ok.nav ok.separate sep keys.symm.subset cl (points_extra same)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro i _ w rd
  obtain ⟨v, read, keep⟩ := same _ _ rd
  exact ⟨v, read, keep 6 (by decide) (by decide) (by decide)⟩

end DCH.Unified.Bootstrap.Functor
