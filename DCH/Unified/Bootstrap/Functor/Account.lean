module

public import DCH.Unified.Bootstrap.Functor.Limit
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

variable {y : Image S j} {nav primary poolSize : ℕ}

theorem account_add (mon : Monotone D) (ok : Valid J (scale J) u x amount)
    (big : 256 ≤ j) (room : u.data.count + 1 ≤ 2 ^ (j+1)) (fresh : p ∉ u.data.live)
    (done : Committed s w (u.add p big room fresh).ret f q y)
    (post : (shadowRun D (u.book.intern p).ret j u.data.idx (addCalls (u.data.rebase (u.book.intern_ok p).1) p big room fresh)).ret.data =
      costState (recordRun hp.toVerticalHeap (u.book.intern p).ret j u.data.idx (addCalls (u.data.rebase (u.book.intern_ok p).1) p big room fresh)).ret.data)
    (navigation : nav + y.runImage.credit ≤ x.runImage.credit +
      runRate S * (shadowRun D (u.book.intern p).ret j u.data.idx (addCalls (u.data.rebase (u.book.intern_ok p).1) p big room fresh)).time + runConst S)
    (paid : primary + 4 * poolSize + y.reserve J ≤ x.reserve J + scale J * ((u.add p big room fresh).time + (j+1))) :
    ∃ balance, Valid J (scale J) (u.add p big room fresh).ret y balance ∧
      updateWork S ticketInternRate (j+1) primary 154 nav poolSize + balance ≤ amount + price M J S * (j+1) := by
  obtain ⟨v, mirror, eq⟩ := ok.mirror
  have tot := update_work S (ticket := ticketInternRate) (n := j+1)
    (primary := primary) (nav := nav) (pool := poolSize) (line := 154) (budget := (j+1))
    (by omega) (by omega) (by omega) (by decide)
  obtain ⟨z, copied, bound⟩ := add_accounted S u mirror p big room fresh mon
    (overhead := extraRate S) post tot navigation paid le_rfl
  rw [eq]
  exact ⟨_, done.valid copied (scale J), bound⟩

theorem account_erase (mon : Monotone D) (ok : Valid J (scale J) u x amount)
    (big : 256 ≤ j) (live : p ∈ u.data.live)
    (done : Committed s w (u.erase p big live).ret f q y)
    (post : (shadowRun D u.book j u.data.idx (eraseCalls u.data p big live)).ret.data =
      costState (recordRun hp.toVerticalHeap u.book j u.data.idx (eraseCalls u.data p big live)).ret.data)
    (navigation : nav + y.runImage.credit ≤ x.runImage.credit +
      runRate S * (shadowRun D u.book j u.data.idx (eraseCalls u.data p big live)).time + runConst S)
    (paid : primary + 4 * poolSize + y.reserve J ≤ x.reserve J + scale J * ((u.erase p big live).time + ((j+1) + (D (j^4))^2))) :
    ∃ balance, Valid J (scale J) (u.erase p big live).ret y balance ∧
      updateWork S ticketLookupRate (j+1) primary 2 nav poolSize + balance ≤ amount + price M J S * ((j+1) + (D (j^4))^2) := by
  obtain ⟨v, mirror, eq⟩ := ok.mirror
  have tot := update_work S (ticket := ticketLookupRate) (n := j+1)
    (primary := primary) (nav := nav) (pool := poolSize) (line := 2) (budget := ((j+1) + (D (j^4))^2))
    (by omega) (by omega) (by omega) (by decide)
  obtain ⟨z, copied, bound⟩ := erase_accounted S u mirror p big live mon
    (overhead := extraRate S) post tot navigation paid le_rfl
  rw [eq]
  exact ⟨_, done.valid copied (scale J), bound⟩

end DCH.Unified.Bootstrap.Functor
