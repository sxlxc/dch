module

public import DCH.Unified.Bootstrap.Functor.EraseVolume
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


def eraseSpace (J : PhysJoinDelete M) (size n : ℕ) := size + J.C * (1 + n) + 1 + (10 * n + 6)

theorem erasePrimary_runs (ok : Valid J cp u x amount)
    (big : 256 ≤ j) (live : p ∈ u.data.live)
    (heap : s.heap = x.data ∪ f) (dis : x.data.Disjoint f)
    (book : BookAt s x.tickets u.book x.dir)
    (bank : ∀ k : Fin 16, 4 ≤ k.val → s.reg (saved J S k) = x.bank k)
    (arg : s.reg (ticketMap J S 18) = .ptr (x.dir.tkAddr (u.book.tag p))) :
    ∃ t ts' pool, ∃ l : Layout j, ∃ desk work,
      (erasePrimary J S).Runs s t (2 * CatalogRegs J + 8 + work) (eraseSpace J s.size u.data.count) ∧
      work + l.bank J ≤ x.layout.bank J + eraseRate J * (j+1) ∧
      CatalogPost s t x (u.erase p big live).ret x.dir x.tickets ts' pool f l desk
        (eraseCalls u.data p big live) ∧
      runArcs ((eraseCalls u.data p big live).map (RecordKeys.Call.named u.book.tag)) ≤ u.data.count := by
  let k := checkedRun (u.data.hit p) (u.data.LiveHit p) (u.data.actual_hit p live)
  let e := u.data.frame.erase k.ret.1.1 k.ret.1.2 k.ret.2.1 k.ret.2.2.1 big Rebuild.logBudget_mono
  have line : k.ret.1.2.line = p := k.ret.2.2.2
  have hit : k.ret.1.2.line ∈ u.data.live := line.symm ▸ live
  have pin : s.reg (ticketMap J S 18) = .ptr (x.dir.tkAddr (u.book.tag k.ret.1.2.line)) := by
    rw [line]; exact arg
  obtain ⟨t, ts, pool, l, desk, work, run, pay, hand, sent, book', same, keys, primary, shape, tidy,
    order, last, journal, _⟩ := erase_run ok e k.ret.2.1 k.ret.2.2.1 hit heap dis book bank pin
  obtain ⟨peak, arcs⟩ := erase_volume ok e k.ret.2.1 k.ret.2.2.1 hit
  refine ⟨t, ts, pool, l, desk, work, run.mono le_rfl (Nat.add_le_add_left peak _), pay,
    ⟨hand, sent, book', same, keys, primary, shape, tidy, ?_, last, journal⟩, arcs⟩
  rw [order, line, ok.order]
  exact (scan_erase u.data p big live).symm

end DCH.Unified.Bootstrap.Functor
